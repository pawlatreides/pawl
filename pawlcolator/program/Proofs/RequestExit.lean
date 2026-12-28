import Proofs.Common

/-! Op 9 `RequestExit`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem requestExit_safe (now : UInt64) : (requestExit now).toUpdateN.Safe :=
  (requestExit now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => VaultReceipt.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.head _)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => VaultReceipt.set_fits _ _ (by decide))

theorem requestExit_bounded (now : UInt64) : (requestExit now).toUpdateN.Bounded := by
  refine (requestExit now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [requestExit, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [requestExit, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  svm_query_bounds [requestExit]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ long; decide)
    | trace_state

theorem requestExit_row : ((9 : UInt8), CheckedDispatch.exactly RequestExit.count
    (Handler.entry requestExit LeanSVM.getClockSlot E.aliased)) ∈ rows := by
  have same : requestExitEntry = CheckedDispatch.exactly RequestExit.count
      (Handler.entry requestExit LeanSVM.getClockSlot E.aliased) :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly RequestExit.count e)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  rw [← same]
  simp [rows]

/-- **What every successful `RequestExit` on the deployed dispatcher did.** Only the owner can ask, for at most the shares
of the receipt. It makes no call, and changes nothing but the request on that receipt. -/
structure RequestExitDid (d : Attempt dispatch 9 RequestExit.count) (shares ready : UInt64) : Prop where
  signed : d.key RequestExit.owner ∈ d.sg
  owner : (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key RequestExit.receipt)).data).owner = d.key RequestExit.owner
  ofPool : (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key RequestExit.receipt)).data).vault = d.key RequestExit.pool
  asked : shares = byteArrayReadU64 d.ix 1
  some_ : 0 < shares
  held : shares ≤ (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key RequestExit.receipt)).data).shares
  waits : ready.toNat = d.c.slot.toNat + WAIT.toNat
  quiet : d.calls = []
  wrote : WroteBut d.c d.committed d.pid [(d.key RequestExit.receipt, (VaultReceipt.set
    [.pendingWithdrawShares shares, .withdrawUnlockSlot ready, .withdrawRequestSlot d.c.slot]).words)] []

theorem requestExit_did (d : Attempt dispatch 9 RequestExit.count) (ok : d.ok) : ∃ a b, RequestExitDid d a b := by
  obtain ⟨_, _, sat, a, b, read, plan⟩ := d.met requestExit dispatch_rows requestExit_row (requestExit_safe _)
    (requestExit_bounded _) ok
  obtain ⟨_, quiet, wrote⟩ := d.quiet_did requestExit dispatch_rows requestExit_row (requestExit_safe _)
    (requestExit_bounded _) (fun _ _ _ _ => rfl) ok
  have wrote := wrote a b read plan
  spec_facts [requestExit, Pool.account, Pool.accountOf, VaultReceipt.account, VaultReceipt.accountOf] at sat
  obtain ⟨_, _, signed⟩ := sat
  svm_query_ok [requestExit, VaultReceipt.q.shares, Pool.q.isOpen] at read
  obtain ⟨_, vault, owner, amounts, eq⟩ := read
  subst eq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at amounts
  exact ⟨_, b, ⟨signed, of_decide_eq_true owner, of_decide_eq_true vault, rfl, amounts.1, amounts.2,
    requestExit_math (now := d.c.slot) plan, quiet, wrote⟩⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
