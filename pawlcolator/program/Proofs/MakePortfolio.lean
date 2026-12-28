import Proofs.Common

/-! Op 4 `MakePortfolio`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem makePortfolio_safe (signer : PdaSigner (Fin MakePortfolio.count)) (now : UInt64) : (makePortfolio signer now).toUpdateN.Safe :=
  (makePortfolio signer now).toVerifiedHandlerN.safe (tSpecs := fun _ => Pool.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => Pool.set_fits _ _ (by decide))

theorem makePortfolio_bounded (signer : PdaSigner (Fin MakePortfolio.count)) (now : UInt64) : (makePortfolio signer now).toUpdateN.Bounded := by
  refine (makePortfolio signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [makePortfolio, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [makePortfolio, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.2.1.minSize (by decide))
  have h2 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  have h3 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.1.minSize (by decide))
  have h4 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.2.1.minSize (by decide))
  svm_query_bounds [makePortfolio, DslPubkeyQuery.keyIsZero, DslPubkeyQuery.readKey, keyless]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ h2; decide)
    | (refine Nat.le_trans ?_ h3; decide)
    | (refine Nat.le_trans ?_ h4; decide)
    | trace_state

abbrev makePortfolioGate := (signsAs MakePortfolio.pool).storedBump MakePortfolio.pool Pool.bumpOff
theorem makePortfolio_row : ((4 : UInt8), CheckedDispatch.exactly MakePortfolio.count
    (Handler.signedEntryWith makePortfolioGate (fun s n => (makePortfolio s n).toVerifiedHandlerN) portfolioCall always E.aliased)) ∈ rows := by
  have same : makePortfolioEntry = CheckedDispatch.exactly MakePortfolio.count
      (Handler.signedEntryWith makePortfolioGate (fun s n => (makePortfolio s n).toVerifiedHandlerN) portfolioCall always E.aliased) := by
    funext input
    refine congrFun (congrArg (fun e => CheckedDispatch.exactly MakePortfolio.count e) (funext fun i => ?_)) input
    refine (DslEvent.verifiedBody_eq ..).trans ?_
    rfl
  rw [← same]
  simp [rows]

theorem makePortfolio_sized : Handler.WellSized (portfolioCall) where
  ixAligned := by decide
  ixFits _ _ _ := by change 1 ≤ _; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 3 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `MakePortfolio` on the deployed dispatcher did.** It works once, the fees of this market go to an
auction for PAWL in toly's reward program, and both buffers are owned by toly's insurance program. -/
structure MakePortfolioDid (d : Attempt dispatch 4 MakePortfolio.count) : Prop where
  signed : d.key MakePortfolio.portfolio ∈ d.sg
  pool : IsRecord (d.c.acctOrEmpty (d.key MakePortfolio.pool)) d.pid Pool.size Pool.marker
  once : (Pool.readBytes (d.c.acctOrEmpty (d.key MakePortfolio.pool)).data).portfolio = ⟨0, 0, 0, 0⟩
  market : (Pool.readBytes (d.c.acctOrEmpty (d.key MakePortfolio.pool)).data).market = d.key MakePortfolio.mkt
  auction : (d.c.acctOrEmpty (d.key MakePortfolio.auction)).owner = REWARD
  forPawl : byteArrayReadPubkey (d.c.acctOrEmpty (d.key MakePortfolio.auction)).data
    Percolator.Reward.Rec.Reward.targetMintOff.toNat = PAWL
  insurance : (d.c.acctOrEmpty (d.key MakePortfolio.insurance)).owner = INSURANCE
  buffer : (d.c.acctOrEmpty (d.key MakePortfolio.buffer)).owner = INSURANCE
  call : ∃ made keys, d.calls = [made] ∧ made.Is CORE keys [5]
  signers : ∀ made ∈ d.calls, ∀ k w, made.hasAccount k w true → k ∈ d.sg ∨ k = d.key MakePortfolio.pool
  wrote : WroteBut d.c d.committed d.pid
    [(d.key MakePortfolio.pool, (Pool.set [.portfolio (d.key MakePortfolio.portfolio)]).words)]
    [d.key MakePortfolio.portfolio]

theorem makePortfolio_did (d : Attempt dispatch 4 MakePortfolio.count) (ok : d.ok) : MakePortfolioDid d := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, _, did⟩ := d.met_signed_with (fun s n => (makePortfolio s n).toVerifiedHandlerN)
    dispatch_rows makePortfolio_row (fun _ => makePortfolio_safe _ _) (fun _ => makePortfolio_bounded _ _) makePortfolio_sized ok
  obtain ⟨made, signers⟩ := did a b read plan
  have core := made.program rfl _ rfl
  have sat0 := sat _ (.head _)
  have signed := of_decide_eq_true ((sat _ (.tail _ (.head _))).signer rfl)
  simp (disch := first | rfl | decide) only [Pool.account, Pool.accountOf, Attempt.sat_record] at sat0
  svm_query_ok [makePortfolio, keyless, DslPubkeyQuery.keyIsZero, DslPubkeyQuery.readKey, DslPubkeyQuery.keyEqConst] at read
  obtain ⟨once, _, market, auction, _, _, _, _, _, _, forPawl, ⟨insurance, _⟩, ⟨buffer, _⟩, eq⟩ := read
  subst eq
  obtain ⟨one, calls, is⟩ := made.called
  exact ⟨signed, sat0.2.2, of_decide_eq_true once, of_decide_eq_true market, of_decide_eq_true auction,
    of_decide_eq_true forPawl, of_decide_eq_true insurance, of_decide_eq_true buffer, ⟨one, _, calls, core ▸ is⟩, signers,
    made.wrote⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
