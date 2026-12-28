import Proofs.Common

/-! Op 7 `Settle`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem settle_safe (signer : PdaSigner (Fin Settle.count)) (now : UInt64) : (settle signer now).toUpdateN.Safe :=
  two_safe _ rfl rfl (.head _) (.tail _ (.head _)) (.head _) rfl rfl rfl rfl
    (fun _ _ _ => Pool.set_fits _ _ (by decide)) (fun _ _ _ => VaultReceipt.set_fits _ _ (by decide))

theorem settle_bounded (signer : PdaSigner (Fin Settle.count)) (now : UInt64) : (settle signer now).toUpdateN.Bounded := by
  refine (settle signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [settle, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [settle, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have h2 := UInt64.le_iff_toNat_le.mp (sat.2.2.1.minSize (by decide))
  have h3 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  have h4 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.1.minSize (by decide))
  svm_query_bounds [settle, emptyPlace, readPrices]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ h2; decide)
    | (refine Nat.le_trans ?_ h3; decide)
    | (refine Nat.le_trans ?_ h4; decide)
    | (refine Nat.le_trans ?_ long; decide)
    | (split <;> (refine Nat.le_trans ?_ h3; decide))

abbrev settleGate := (signsAs Settle.pool).storedBump Settle.pool Pool.bumpOff
set_option maxRecDepth 4000 in
theorem settle_row : ((7 : UInt8), CheckedDispatch.exactly Settle.count
    (Handler.signedEntryWith settleGate (fun s n => (settle s n).toVerifiedHandlerN) settleCall always E.aliased)) ∈ rows := by
  have same : settleEntry = CheckedDispatch.exactly Settle.count
      (Handler.signedEntryWith settleGate (fun s n => (settle s n).toVerifiedHandlerN) settleCall always E.aliased) := by
    funext input
    refine congrFun (congrArg (fun e => CheckedDispatch.exactly Settle.count e) (funext fun i => ?_)) input
    refine (DslEvent.verifiedBody_eq ..).trans ?_
    rfl
  rw [← same]
  simp [rows]

theorem settle_sized : Handler.WellSized (settleCall) where
  ixAligned := by decide
  ixFits _ _ _ := by change 9 ≤ _; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 7 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `Settle` on the deployed dispatcher did.** Anybody may ask for it. It turns a waiting deposit
of this pool into a receipt of the same owner (the owner is not written), at the rule of `SettleFair`, and the one call
moves exactly the deposit from the pool's own account into its portfolio in toly's Core. -/
structure SettleDid (d : Attempt dispatch 7 Settle.count) (a : SettleSeen) (b : SettlePlan) : Prop where
  ofPool : (Join.readBytes (d.c.acctOrEmpty (d.key Settle.join)).data).vault = d.key Settle.pool
  pool : IsRecord (d.c.acctOrEmpty (d.key Settle.pool)) d.pid Pool.size Pool.marker
  join : IsRecord (d.c.acctOrEmpty (d.key Settle.join)) d.pid VaultReceipt.size Join.marker
  portfolio : (Pool.readBytes (d.c.acctOrEmpty (d.key Settle.pool)).data).portfolio = d.key Settle.portfolio
  market : (Pool.readBytes (d.c.acctOrEmpty (d.key Settle.pool)).data).market = d.key Settle.mkt
  adapter : (Pool.readBytes (d.c.acctOrEmpty (d.key Settle.pool)).data).adapter = d.key Settle.adapter
  money : (Pool.readBytes (d.c.acctOrEmpty (d.key Settle.pool)).data).money = d.key Settle.money
  amountIs : a.amount = (Join.readBytes (d.c.acctOrEmpty (d.key Settle.join)).data).amount
  atLeastIs : a.atLeast = (Join.readBytes (d.c.acctOrEmpty (d.key Settle.join)).data).atLeast
  readyIs : a.ready = (Join.readBytes (d.c.acctOrEmpty (d.key Settle.join)).data).ready
  liveIs : a.live = (Pool.readBytes (d.c.acctOrEmpty (d.key Settle.pool)).data).live
  /-- What a newcomer pays for: the portfolio's capital, its locked margin, and the unpaid gain of its one position. -/
  valueIs : a.value.toNat = (byteArrayReadU64 (d.c.acctOrEmpty (d.key Settle.portfolio)).data 104).toNat +
    (byteArrayReadU64 (d.c.acctOrEmpty (d.key Settle.portfolio)).data 112).toNat +
    (byteArrayReadU64 (d.c.acctOrEmpty (d.key Settle.portfolio)).data
      (Portfolio.placeOff 0 + Percolator.Rec.Leg.posPnlOff).toNat).toNat
  fair : SettleFair a d.c.slot b
  call : ∃ made keys, d.calls = [made] ∧ made.Is CORE keys (6 :: u64ToLeBytes a.amount)
  signers : ∀ made ∈ d.calls, ∀ k w, made.hasAccount k w true → k ∈ d.sg ∨ k = d.key Settle.pool
  wrote : WroteBut d.c d.committed d.pid
    [(d.key Settle.pool, (Pool.set [.live b.live]).words),
     (d.key Settle.join, (VaultReceipt.set [.header, .shares b.shares, .lastDepositSlot d.c.slot,
        .pendingWithdrawShares 0, .withdrawUnlockSlot 0, .startSlot d.c.slot, .withdrawRequestSlot 0, .exitCapPayout 0,
        .minShares b.shares, .cumShareSlots 0, .lastAccrualSlot 0]).words)]
    [d.key Settle.portfolio, d.key Settle.money, d.key Settle.vault]

theorem settle_did (d : Attempt dispatch 7 Settle.count) (ok : d.ok) : ∃ a b, SettleDid d a b := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, _, did⟩ := d.met_signed_with (fun s n => (settle s n).toVerifiedHandlerN)
    dispatch_rows settle_row (fun _ => settle_safe _ _) (fun _ => settle_bounded _ _) settle_sized ok
  obtain ⟨made, signers⟩ := did a b read plan
  have core := made.program rfl _ rfl
  have sat0 := sat _ (.head _)
  have sat1 := sat _ (.tail _ (.head _))
  have fair := settle_math (signer := settleGate.signer d.inputs) (now := d.c.slot) plan
  simp (disch := first | rfl | decide) only [Pool.account, Pool.accountOf, Attempt.sat_record] at sat0
  simp (disch := first | rfl | decide) only [Join.accountOf, Attempt.sat_record] at sat1
  svm_query_ok [settle, emptyPlace, Pool.q.live, Portfolio.q.capital, Portfolio.q.totalLockedMm, Join.q.amount, Join.q.atLeast, Join.q.ready] at read
  obtain ⟨vault, portfolio, market, adapter, money, rest⟩ := read
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cash, sum, value, more, prices, _, eq⟩ := rest
  have total := sum_ok sum
  have all := sum_ok more
  rw [total] at all
  obtain ⟨one, calls, is⟩ := made.called
  exact ⟨a, b, ⟨of_decide_eq_true vault, sat0.2.2, sat1.2.2, of_decide_eq_true portfolio, of_decide_eq_true market,
    of_decide_eq_true adapter, of_decide_eq_true money, eq ▸ rfl, eq ▸ rfl, eq ▸ rfl, eq ▸ rfl, eq ▸ all, fair,
    ⟨one, _, calls, core ▸ is⟩, signers, made.wrote⟩⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
