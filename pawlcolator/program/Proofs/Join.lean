import Proofs.Common

/-! Op 6 `Join`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem makeJoin_safe (now : UInt64) : (makeJoin now).toUpdateN.Safe :=
  (makeJoin now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { signer := true, writable := true, owner := .program, minSize := VaultReceipt.size, exactSize := some VaultReceipt.size, tag := some (0, 0), errTag := E.receipt })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.head _)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => Join.set_fits _ _ (by decide))

theorem makeJoin_bounded (now : UInt64) : (makeJoin now).toUpdateN.Bounded := by
  refine (makeJoin now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [makeJoin, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [makeJoin, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  svm_query_bounds [makeJoin, DslPubkeyQuery.readKey]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ long; decide)
    | trace_state

theorem makeJoin_row : ((6 : UInt8), CheckedDispatch.exactly MakeJoin.count
    (Handler.entry makeJoin LeanSVM.getClockSlot E.aliased)) ∈ rows := by
  have same : makeJoinEntry = CheckedDispatch.exactly MakeJoin.count
      (Handler.entry makeJoin LeanSVM.getClockSlot E.aliased) :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly MakeJoin.count e)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  rw [← same]
  simp [rows]

abbrev makeJoinCall : BoundCpiSpecExt (Fin MakeJoin.count) JoinSeen UInt64 :=
  usdcCall MakeJoin.token MakeJoin.source MakeJoin.mint MakeJoin.money MakeJoin.owner fun a _ => a.amount

theorem makeJoin_sized : Handler.WellSized makeJoinCall where
  ixAligned := by decide
  ixFits _ _ _ := by change 10 ≤ _; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 4 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `Join` on the deployed dispatcher did.** The payer signed, the new record names that payer as its
owner and this pool, holds exactly the amount paid, and waits the full wait. No share is made yet. -/
structure MakeJoinDid (d : Attempt dispatch 6 MakeJoin.count) (a : JoinSeen) (ready : UInt64) : Prop where
  signed : d.key MakeJoin.owner ∈ d.sg
  pool : IsRecord (d.c.acctOrEmpty (d.key MakeJoin.pool)) d.pid Pool.size Pool.marker
  opened : (Pool.readBytes (d.c.acctOrEmpty (d.key MakeJoin.pool)).data).isOpen = 1
  money : (Pool.readBytes (d.c.acctOrEmpty (d.key MakeJoin.pool)).data).money = d.key MakeJoin.money
  asked : a.amount = byteArrayReadU64 d.ix 1 ∧ a.atLeast = byteArrayReadU64 d.ix 9
  waits : ready.toNat = d.c.slot.toNat + WAIT.toNat
  call : ∃ made keys, d.calls = [made] ∧ made.Is splTokenProgId keys (12 :: (u64ToLeBytes a.amount ++ [6]))
  wrote : WroteBut d.c d.committed d.pid
    [(d.key MakeJoin.join, (Join.set [.header, .vault (d.key MakeJoin.pool), .owner (d.key MakeJoin.owner),
        .amount a.amount, .atLeast a.atLeast, .ready ready]).words)]
    [d.key MakeJoin.source, d.key MakeJoin.money]

theorem makeJoin_did (d : Attempt dispatch 6 MakeJoin.count) (ok : d.ok) : ∃ a b, MakeJoinDid d a b := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, did⟩ := d.met_calls makeJoin (spec := makeJoinCall) (when_ := always) dispatch_rows
    makeJoin_row (makeJoin_safe _) (makeJoin_bounded _) makeJoin_sized (fun _ _ _ _ => rfl) ok
  have made := did a b read plan
  have token := made.program rfl _ rfl
  have sat0 := sat _ (.head _)
  have signed := of_decide_eq_true ((sat _ (.tail _ (.tail _ (.head _)))).signer rfl)
  simp (disch := first | rfl | decide) only [Pool.account, Pool.accountOf, Attempt.sat_record] at sat0
  have waits : b.toNat = d.c.slot.toNat + WAIT.toNat := by
    svm_query_ok [makeJoin] at plan
    exact add_ok plan
  svm_query_ok [makeJoin, Pool.q.isOpen, DslPubkeyQuery.readKey] at read
  obtain ⟨opened, money, _, _, _, _, _, eq⟩ := read
  subst eq
  obtain ⟨one, calls, is⟩ := made.called
  exact ⟨_, b, ⟨signed, sat0.2.2, opened, of_decide_eq_true money, ⟨rfl, rfl⟩, waits, ⟨one, _, calls, token ▸ is⟩,
    made.wrote⟩⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
