import Proofs.Common

/-! Op 1 `Deposit`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem deposit_safe (now : UInt64) : (deposit now).toUpdateN.Safe :=
  two_safe _ rfl rfl (.head _) (.tail _ (.head _)) (.head _) rfl rfl rfl rfl
    (fun _ _ _ => Pool.set_fits _ _ (by decide)) (fun _ _ _ => VaultReceipt.set_fits _ _ (by decide))

theorem deposit_bounded (now : UInt64) : (deposit now).toUpdateN.Bounded := by
  refine (deposit now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [deposit, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [deposit, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  svm_query_bounds [deposit, DslPubkeyQuery.keyIsZero, DslPubkeyQuery.readKey]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ long; decide)
    | trace_state

theorem deposit_row : ((1 : UInt8), CheckedDispatch.exactly Deposit.count
    (Handler.entry deposit LeanSVM.getClockSlot E.aliased)) ∈ rows := by
  have same : depositEntry = CheckedDispatch.exactly Deposit.count
      (Handler.entry deposit LeanSVM.getClockSlot E.aliased) :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly Deposit.count e)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  rw [← same]
  simp [rows]

abbrev depositCall : BoundCpiSpecExt (Fin Deposit.count) DepositSeen DepositPlan :=
  usdcCall Deposit.token Deposit.source Deposit.mint Deposit.money Deposit.owner fun a _ => a.amount

theorem deposit_sized : Handler.WellSized depositCall where
  ixAligned := by decide
  ixFits _ _ _ := by change 10 ≤ _; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 4 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

theorem deposit_math {now slot : UInt64} {a : DepositSeen} {b : DepositPlan}
    (h : ((deposit now).compute a slot).eval = .ok b) : b.live.toNat = a.live.toNat + a.amount.toNat ∧
      b.live.toNat ≤ TARGET.toNat ∧ b.shares.toNat = a.shares.toNat + a.amount.toNat := by
  svm_query_ok [deposit] at h
  obtain ⟨l, live, cap, s, shares, rfl⟩ := h
  exact ⟨add_ok live, UInt64.le_iff_toNat_le.mp cap, add_ok shares⟩

/-- **What every successful `Deposit` on the deployed dispatcher did.** The payer signed, one share is written for one unit
of USDC, the pool never goes above its target, and the one call pays exactly that much into the pool's own account. -/
structure DepositDid (d : Attempt dispatch 1 Deposit.count) (a : DepositSeen) (b : DepositPlan) : Prop where
  signed : d.key Deposit.owner ∈ d.sg
  pool : IsRecord (d.c.acctOrEmpty (d.key Deposit.pool)) d.pid Pool.size Pool.marker
  closed : (Pool.readBytes (d.c.acctOrEmpty (d.key Deposit.pool)).data).isOpen = 0
  money : (Pool.readBytes (d.c.acctOrEmpty (d.key Deposit.pool)).data).money = d.key Deposit.money
  rule : b.live.toNat = a.live.toNat + a.amount.toNat ∧ b.live.toNat ≤ TARGET.toNat ∧
    b.shares.toNat = a.shares.toNat + a.amount.toNat
  call : ∃ made keys, d.calls = [made] ∧ made.Is splTokenProgId keys (12 :: (u64ToLeBytes a.amount ++ [6]))
  wrote : WroteBut d.c d.committed d.pid
    [(d.key Deposit.pool, (Pool.set [.live b.live]).words),
     (d.key Deposit.receipt, (VaultReceipt.set [.header, .vault a.pool, .owner a.owner, .shares b.shares,
        .lastDepositSlot d.c.slot, .startSlot d.c.slot, .minShares b.shares]).words)]
    [d.key Deposit.source, d.key Deposit.money]

theorem deposit_did (d : Attempt dispatch 1 Deposit.count) (ok : d.ok) : ∃ a b, DepositDid d a b := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, did⟩ := d.met_calls deposit (spec := depositCall) (when_ := always) dispatch_rows
    deposit_row (deposit_safe _) (deposit_bounded _) deposit_sized (fun _ _ _ _ => rfl) ok
  have made := did a b read plan
  have token := made.program rfl _ rfl
  have sat0 := sat _ (.head _)
  have signed := of_decide_eq_true ((sat _ (.tail _ (.tail _ (.head _)))).signer rfl)
  simp (disch := first | rfl | decide) only [Pool.account, Pool.accountOf, Attempt.sat_record] at sat0
  svm_query_ok [deposit, Pool.q.isOpen] at read
  obtain ⟨closed, _, _, _, _, _, money, _⟩ := read
  obtain ⟨one, calls, is⟩ := made.called
  exact ⟨a, b, ⟨signed, sat0.2.2, closed, of_decide_eq_true money, deposit_math (now := d.c.slot) plan,
    ⟨one, _, calls, token ▸ is⟩, made.wrote⟩⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
