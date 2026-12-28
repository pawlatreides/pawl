import Proofs.Common

/-! Op 2 `Refund`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem refund_safe (signer : PdaSigner (Fin Refund.count)) (now : UInt64) : (refund signer now).toUpdateN.Safe :=
  two_safe _ rfl rfl (.head _) (.tail _ (.head _)) (.head _) rfl rfl rfl rfl
    (fun _ _ _ => Pool.set_fits _ _ (by decide)) (fun _ _ _ => VaultReceipt.set_fits _ _ (by decide))

theorem refund_bounded (signer : PdaSigner (Fin Refund.count)) (now : UInt64) : (refund signer now).toUpdateN.Bounded := by
  refine (refund signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [refund, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [refund, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  svm_query_bounds [refund]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ h2; decide)
    | (refine Nat.le_trans ?_ h3; decide)
    | (refine Nat.le_trans ?_ long; decide)
    | trace_state

abbrev refundCall : BoundCpiSpecExt (Fin Refund.count) RefundSeen Unit :=
  usdcCall Refund.token Refund.money Refund.mint Refund.dest Refund.pool fun a _ => a.amount

abbrev refundGate := (signsAs Refund.pool).storedBump Refund.pool Pool.bumpOff
theorem refund_row : ((2 : UInt8), CheckedDispatch.exactly Refund.count
    (Handler.signedEntryWith refundGate (fun s n => (refund s n).toVerifiedHandlerN) refundCall always E.aliased)) ∈ rows := by
  have same : refundEntry = CheckedDispatch.exactly Refund.count
      (Handler.signedEntryWith refundGate (fun s n => (refund s n).toVerifiedHandlerN) refundCall always E.aliased) := by
    funext input
    refine congrFun (congrArg (fun e => CheckedDispatch.exactly Refund.count e) (funext fun i => ?_)) input
    refine (DslEvent.verifiedBody_eq ..).trans ?_
    rfl
  rw [← same]
  simp [rows]

theorem refund_sized : Handler.WellSized (refundCall) where
  ixAligned := by decide
  ixFits _ _ _ := by change 10 ≤ _; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 4 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `Refund` on the deployed dispatcher did.** Only the owner can ask for it, only before
opening, never for more than the receipt holds, and the one call pays exactly that much USDC from the pool's own account. -/
structure RefundDid (d : Attempt dispatch 2 Refund.count) (a : RefundSeen) : Prop where
  signed : d.key Refund.owner ∈ d.sg
  owner : (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Refund.receipt)).data).owner = d.key Refund.owner
  ofPool : (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Refund.receipt)).data).vault = d.key Refund.pool
  pool : IsRecord (d.c.acctOrEmpty (d.key Refund.pool)) d.pid Pool.size Pool.marker
  receipt : IsRecord (d.c.acctOrEmpty (d.key Refund.receipt)) d.pid VaultReceipt.size VaultReceipt.marker
  closed : (Pool.readBytes (d.c.acctOrEmpty (d.key Refund.pool)).data).isOpen = 0
  money : (Pool.readBytes (d.c.acctOrEmpty (d.key Refund.pool)).data).money = d.key Refund.money
  asked : a.amount = byteArrayReadU64 d.ix 1
  sharesIs : a.shares = (VaultReceipt.readBytes (d.c.acctOrEmpty (d.key Refund.receipt)).data).shares
  liveIs : a.live = (Pool.readBytes (d.c.acctOrEmpty (d.key Refund.pool)).data).live
  amounts : 0 < a.amount.toNat ∧ a.amount.toNat ≤ a.shares.toNat ∧ a.amount.toNat ≤ a.live.toNat
  call : ∃ made keys, d.calls = [made] ∧ made.Is splTokenProgId keys (12 :: (u64ToLeBytes a.amount ++ [6]))
  signers : ∀ made ∈ d.calls, ∀ k w, made.hasAccount k w true → k ∈ d.sg ∨ k = d.key Refund.pool
  wrote : WroteBut d.c d.committed d.pid
    [(d.key Refund.pool, (Pool.set [.live (a.live - a.amount)]).words),
     (d.key Refund.receipt, (VaultReceipt.set [.shares (a.shares - a.amount), .minShares (a.shares - a.amount)]).words)]
    [d.key Refund.money, d.key Refund.dest]

theorem refund_did (d : Attempt dispatch 2 Refund.count) (ok : d.ok) : ∃ a, RefundDid d a := by
  obtain ⟨⟨_, _, sat, a, u, read, plan⟩, _, did⟩ := d.met_signed_with (fun s n => (refund s n).toVerifiedHandlerN)
    dispatch_rows refund_row (fun _ => refund_safe _ _) (fun _ => refund_bounded _ _) refund_sized ok
  obtain ⟨made, signers⟩ := did a u read plan
  have token := made.program rfl _ rfl
  spec_facts [refund, Pool.account, Pool.accountOf, VaultReceipt.account, VaultReceipt.accountOf] at sat
  obtain ⟨⟨_, pool⟩, ⟨_, receipt⟩, signed, _⟩ := sat
  have amounts := refund_math (signer := refundGate.signer d.inputs) (now := d.c.slot) plan
  svm_query_ok [refund, Pool.q.isOpen, Pool.q.live, VaultReceipt.q.shares] at read
  obtain ⟨closed, money, _, _, _, vault, owner, eq⟩ := read
  obtain ⟨one, calls, is⟩ := made.called
  refine ⟨a, ⟨signed, of_decide_eq_true owner, of_decide_eq_true vault, pool, receipt, closed, of_decide_eq_true money,
    eq ▸ rfl, eq ▸ rfl, eq ▸ rfl, amounts, ⟨one, _, calls, token ▸ is⟩, signers, ?_⟩⟩
  exact made.wrote
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
