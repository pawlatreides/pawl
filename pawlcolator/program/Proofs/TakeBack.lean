import Proofs.Common

/-! Op 8 `TakeBack`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem takeBack_safe (signer : PdaSigner (Fin TakeBack.count)) (now : UInt64) : (takeBack signer now).toUpdateN.Safe := by
  refine (takeBack signer now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Join.accountOf VaultReceipt.size { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.head _)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  have rest := Join.set_fits (n := VaultReceipt.size.toNat) [.amount 0, .atLeast 0, .ready 0] (by decide)
  intro f listed
  rcases List.mem_cons.mp listed with rfl | listed
  · change 0 + 8 ≤ 152
    decide
  · exact rest f listed

theorem takeBack_bounded (signer : PdaSigner (Fin TakeBack.count)) (now : UInt64) : (takeBack signer now).toUpdateN.Bounded := by
  refine (takeBack signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [takeBack, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [takeBack, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  svm_query_bounds [takeBack]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ h2; decide)
    | (refine Nat.le_trans ?_ h3; decide)
    | (refine Nat.le_trans ?_ long; decide)
    | trace_state

abbrev takeBackCall : BoundCpiSpecExt (Fin TakeBack.count) TakeBackSeen Unit :=
  usdcCall TakeBack.token TakeBack.money TakeBack.mint TakeBack.dest TakeBack.pool fun a _ => a.amount

abbrev takeBackGate := (signsAs TakeBack.pool).storedBump TakeBack.pool Pool.bumpOff
theorem takeBack_row : ((8 : UInt8), CheckedDispatch.exactly TakeBack.count
    (Handler.signedEntryWith takeBackGate (fun s n => (takeBack s n).toVerifiedHandlerN) takeBackCall always E.aliased)) ∈ rows := by
  have same : takeBackEntry = CheckedDispatch.exactly TakeBack.count
      (Handler.signedEntryWith takeBackGate (fun s n => (takeBack s n).toVerifiedHandlerN) takeBackCall always E.aliased) := by
    funext input
    refine congrFun (congrArg (fun e => CheckedDispatch.exactly TakeBack.count e) (funext fun i => ?_)) input
    refine (DslEvent.verifiedBody_eq ..).trans ?_
    rfl
  rw [← same]
  simp [rows]

theorem takeBack_sized : Handler.WellSized (takeBackCall) where
  ixAligned := by decide
  ixFits _ _ _ := by change 10 ≤ _; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 4 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `TakeBack` on the deployed dispatcher did.** Only the owner of the waiting deposit can ask for
it, only after its window, and the one call pays back exactly the deposit. The record is blank afterwards. -/
structure TakeBackDid (d : Attempt dispatch 8 TakeBack.count) (a : TakeBackSeen) : Prop where
  signed : d.key TakeBack.owner ∈ d.sg
  owner : (Join.readBytes (d.c.acctOrEmpty (d.key TakeBack.join)).data).owner = d.key TakeBack.owner
  ofPool : (Join.readBytes (d.c.acctOrEmpty (d.key TakeBack.join)).data).vault = d.key TakeBack.pool
  pool : IsRecord (d.c.acctOrEmpty (d.key TakeBack.pool)) d.pid Pool.size Pool.marker
  join : IsRecord (d.c.acctOrEmpty (d.key TakeBack.join)) d.pid VaultReceipt.size Join.marker
  money : (Pool.readBytes (d.c.acctOrEmpty (d.key TakeBack.pool)).data).money = d.key TakeBack.money
  amountIs : a.amount = (Join.readBytes (d.c.acctOrEmpty (d.key TakeBack.join)).data).amount
  readyIs : a.ready = (Join.readBytes (d.c.acctOrEmpty (d.key TakeBack.join)).data).ready
  late : a.ready.toNat + WINDOW.toNat < d.c.slot.toNat
  call : ∃ made keys, d.calls = [made] ∧ made.Is splTokenProgId keys (12 :: (u64ToLeBytes a.amount ++ [6]))
  signers : ∀ made ∈ d.calls, ∀ k w, made.hasAccount k w true → k ∈ d.sg ∨ k = d.key TakeBack.pool
  wrote : WroteBut d.c d.committed d.pid
    [(d.key TakeBack.join, (Writes.put 0 0 <| Join.set [.amount 0, .atLeast 0, .ready 0]).words)]
    [d.key TakeBack.money, d.key TakeBack.dest]

theorem takeBack_did (d : Attempt dispatch 8 TakeBack.count) (ok : d.ok) : ∃ a, TakeBackDid d a := by
  obtain ⟨⟨_, _, sat, a, u, read, plan⟩, _, did⟩ := d.met_signed_with (fun s n => (takeBack s n).toVerifiedHandlerN)
    dispatch_rows takeBack_row (fun _ => takeBack_safe _ _) (fun _ => takeBack_bounded _ _) takeBack_sized ok
  obtain ⟨made, signers⟩ := did a u read plan
  have token := made.program rfl _ rfl
  spec_facts [takeBack, Pool.account, Pool.accountOf, Join.accountOf] at sat
  obtain ⟨pool, ⟨_, join⟩, signed, _⟩ := sat
  have late := takeBack_math (signer := takeBackGate.signer d.inputs) (now := d.c.slot) plan
  svm_query_ok [takeBack, Join.q.amount, Join.q.ready] at read
  obtain ⟨vault, owner, money, _, _, _, eq⟩ := read
  obtain ⟨one, calls, is⟩ := made.called
  refine ⟨a, ⟨signed, of_decide_eq_true owner, of_decide_eq_true vault, pool, join, of_decide_eq_true money,
    eq ▸ rfl, eq ▸ rfl, late, ⟨one, _, calls, token ▸ is⟩, signers, ?_⟩⟩
  exact made.wrote
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
