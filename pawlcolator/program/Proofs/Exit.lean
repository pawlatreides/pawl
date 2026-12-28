import Proofs.Common

/-! Op 10 `Exit`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem exit_safe (signer : PdaSigner (Fin Exit.count)) (now : UInt64) : (exit signer now).toUpdateN.Safe :=
  two_safe _ rfl rfl (.head _) (.tail _ (.head _)) (.head _) rfl rfl rfl rfl
    (fun _ _ _ => Pool.set_fits _ _ (by decide)) (fun _ _ _ => VaultReceipt.set_fits _ _ (by decide))
theorem exit_bounded (signer : PdaSigner (Fin Exit.count)) (now : UInt64) : (exit signer now).toUpdateN.Bounded := by
  refine (exit signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [exit, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [exit, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have hF := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  svm_query_bounds [exit, readPrices]
  all_goals first
    | refine Nat.le_trans ?_ hP
      decide
    | refine Nat.le_trans ?_ hR
      decide
    | refine Nat.le_trans ?_ hF
      decide
    | (refine Nat.le_trans ?_ long; decide)
    | trace_state

/-! ### Exit: the declared handler is what the program runs -/
abbrev exitGate := (signsAs Exit.pool).storedBump Exit.pool Pool.bumpOff

theorem exitEntry_eq : exitEntry = CheckedDispatch.exactly Exit.count
    (Handler.signedEntryWith exitGate (fun s n => (exit s n).toVerifiedHandlerN) exitCall always E.aliased) := by
  funext input
  refine congrFun (congrArg (fun e => CheckedDispatch.exactly Exit.count e) (funext fun i => ?_)) input
  refine (DslEvent.verifiedBody_eq ..).trans ?_
  rfl


theorem exit_row : ((10 : UInt8), CheckedDispatch.exactly Exit.count
    (Handler.signedEntryWith exitGate (fun s n => (exit s n).toVerifiedHandlerN) exitCall always E.aliased)) ∈ rows := by
  rw [← exitEntry_eq]
  simp [rows]

theorem exit_sized : Handler.WellSized exitCall where
  ixAligned := by decide
  ixFits _ _ _ := by change 9 ≤ 72; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 8 ≤ 616; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `Exit` on the deployed dispatcher did.** -/
structure ExitDid (d : Attempt dispatch 10 Exit.count) (a : ExitSeen) (pay : UInt64) : Prop where
  /-- The owner signed, and the receipt is the owner's, of this pool. -/
  signed : d.key Exit.owner ∈ d.sg
  owner : (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Exit.receipt)).data).owner = d.key Exit.owner
  ofPool : (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Exit.receipt)).data).vault = d.key Exit.pool
  /-- The pool and the receipt are records of this program, and the portfolio is the one that the pool stores. -/
  pool : IsRecord (d.c.acctOrEmpty (d.key Exit.pool)) d.pid Pool.size Pool.marker
  receipt : IsRecord (d.c.acctOrEmpty (d.key Exit.receipt)) d.pid VaultReceipt.size VaultReceipt.marker
  portfolio : (Pool.readBytes (d.c.acctOrEmpty (d.key Exit.pool)).data).portfolio = d.key Exit.portfolio
  /-- The amounts come from those records. -/
  heldIs : a.held = (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Exit.receipt)).data).shares
  pendingIs : a.pending = (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Exit.receipt)).data).pendingWithdrawShares
  readyIs : a.ready = (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Exit.receipt)).data).withdrawUnlockSlot
  liveIs : a.live = (Pool.readBytes (d.c.acctOrEmpty (d.key Exit.pool)).data).live
  askedIs : a.shares = byteArrayReadU64 d.ix 1 ∧ a.least = byteArrayReadU64 d.ix 9
  /-- The cash is the portfolio's capital and locked margin (at 104 and 112). Unpaid gains are not in it. -/
  cashIs : a.cash.toNat = (byteArrayReadU64 (d.c.acctOrEmpty (d.key Exit.portfolio)).data 104).toNat +
    (byteArrayReadU64 (d.c.acctOrEmpty (d.key Exit.portfolio)).data 112).toNat
  /-- The payment follows the rule (`exit_is_fair`: the others lose nothing). -/
  paid : ExitPaid a d.c.slot pay
  /-- One call, to toly's Core, and it asks for exactly `pay`. Nobody signs it but the owner and the pool. -/
  call : ∃ made keys, d.calls = [made] ∧ made.Is CORE keys (7 :: u64ToLeBytes pay)
  signers : ∀ made ∈ d.calls, ∀ k w, made.hasAccount k w true → k ∈ d.sg ∨ k = d.key Exit.pool
  /-- Of this program's records only this pool and this receipt change, with these words. -/
  wrote : WroteBut d.c d.committed d.pid
    [(d.key Exit.pool, (Pool.set [.live (a.live - a.shares)]).words),
     (d.key Exit.receipt, (VaultReceipt.set [.shares (a.held - a.shares), .pendingWithdrawShares (a.pending - a.shares),
        .minShares (if a.oldMin ≤ a.held - a.shares then a.oldMin else a.held - a.shares)]).words)]
    [d.key Exit.portfolio, d.key Exit.dest, d.key Exit.vault]

theorem exit_did (d : Attempt dispatch 10 Exit.count) (ok : d.ok) : ∃ a pay, ExitDid d a pay := by
  obtain ⟨⟨_, _, sat, a, pay, read, plan⟩, _, did⟩ := d.met_signed_with (fun s n => (exit s n).toVerifiedHandlerN)
    dispatch_rows exit_row (fun _ => exit_safe _ _) (fun _ => exit_bounded _ _) exit_sized ok
  obtain ⟨made, signers⟩ := did a pay read plan
  have core := made.program rfl _ rfl
  spec_facts [exit, Pool.account, Pool.accountOf, VaultReceipt.account, VaultReceipt.accountOf] at sat
  obtain ⟨⟨_, pool⟩, ⟨_, receipt⟩, signed, _⟩ := sat
  have paid := exit_math (signer := exitGate.signer d.inputs) (now := d.c.slot) plan
  svm_query_ok [exit, Pool.q.isOpen, Pool.q.live, VaultReceipt.q.shares, VaultReceipt.q.pendingWithdrawShares,
    VaultReceipt.q.withdrawUnlockSlot, VaultReceipt.q.minShares, Portfolio.q.capital, Portfolio.q.totalLockedMm,
    Portfolio.q.totalMm, Portfolio.q.totalIm] at read
  obtain ⟨open_, vault, owner, portfolio, _, _, _, _, cash, sum, eq⟩ := read
  have total := sum_ok sum
  obtain ⟨one, calls, is⟩ := made.called
  refine ⟨a, pay, ⟨signed, of_decide_eq_true owner, of_decide_eq_true vault, pool, receipt, of_decide_eq_true portfolio,
    eq ▸ rfl, eq ▸ rfl, eq ▸ rfl, eq ▸ rfl, ⟨eq ▸ rfl, eq ▸ rfl⟩, eq ▸ total, paid, ⟨one, _, calls, core ▸ is⟩, signers, ?_⟩⟩
  exact made.wrote
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
