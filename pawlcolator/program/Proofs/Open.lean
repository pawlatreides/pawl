import Proofs.Common

/-! Op 3 `Open`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem openPool_safe (signer : PdaSigner (Fin Open.count)) (now : UInt64) : (openPool signer now).toUpdateN.Safe :=
  (openPool signer now).toVerifiedHandlerN.safe (tSpecs := fun _ => Pool.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => Pool.set_fits _ _ (by decide))

theorem openPool_bounded (signer : PdaSigner (Fin Open.count)) (now : UInt64) : (openPool signer now).toUpdateN.Bounded := by
  refine (openPool signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [openPool, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [openPool, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.1.minSize (by decide))
  svm_query_bounds [openPool]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | trace_state

abbrev openGate := (signsAs Open.pool).storedBump Open.pool Pool.bumpOff
theorem open_row : ((3 : UInt8), CheckedDispatch.exactly Open.count
    (Handler.entryPda openGate openPool E.aliased)) ∈ rows := by
  have same : openEntry = CheckedDispatch.exactly Open.count (Handler.entryPda openGate openPool E.aliased) :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly Open.count e)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  rw [← same]
  simp [rows]

/-- **What every successful `Open` on the deployed dispatcher checked.** It works once, for anybody, only when the deposits
are exactly the target, with the accounts that the pool stores, in an active market whose price is young. Its two calls
to toly's Core (pay the target in, then let PropAMM trade) are tested, and not described here. -/
structure OpenChecked (d : Attempt dispatch 3 Open.count) : Prop where
  pool : IsRecord (d.c.acctOrEmpty (d.key Open.pool)) d.pid Pool.size Pool.marker
  once : (Pool.readBytes (d.c.acctOrEmpty (d.key Open.pool)).data).isOpen = 0
  full : (Pool.readBytes (d.c.acctOrEmpty (d.key Open.pool)).data).live = TARGET
  portfolio : (Pool.readBytes (d.c.acctOrEmpty (d.key Open.pool)).data).portfolio = d.key Open.portfolio
  money : (Pool.readBytes (d.c.acctOrEmpty (d.key Open.pool)).data).money = d.key Open.money
  quote : (Pool.readBytes (d.c.acctOrEmpty (d.key Open.pool)).data).quote = d.key Open.quote
  market : (Pool.readBytes (d.c.acctOrEmpty (d.key Open.pool)).data).market = d.key Open.mkt
  active : (Percolator.Rec.Market.readBytes (d.c.acctOrEmpty (d.key Open.mkt)).data).status = Percolator.STATUS_ACTIVE
  young : d.c.slot - (Percolator.Rec.Market.readBytes (d.c.acctOrEmpty (d.key Open.mkt)).data).lastOracleSlot ≤ MAX_AGE

theorem open_checked (d : Attempt dispatch 3 Open.count) (ok : d.ok) : OpenChecked d := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, _⟩ := d.met_pda openPool dispatch_rows open_row (fun _ => openPool_safe _ _)
    (fun _ => openPool_bounded _ _) ok
  have sat0 := sat _ (.head _)
  simp (disch := first | rfl | decide) only [Pool.account, Pool.accountOf, Attempt.sat_record] at sat0
  svm_query_ok [openPool, Pool.q.isOpen, Pool.q.live, Pool.q.bump, Percolator.Rec.Market.q.status,
    Percolator.Rec.Market.q.lastOracleSlot] at read
  svm_query_ok [openPool] at plan
  obtain ⟨once, full, _, portfolio, money, quote, market, active, _, _, _, eq⟩ := read
  subst eq
  exact ⟨sat0.2.2, once, full, of_decide_eq_true portfolio, of_decide_eq_true money, of_decide_eq_true quote,
    of_decide_eq_true market, active, plan⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
