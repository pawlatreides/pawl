import Proofs.Common

/-! Op 5 `MakePrices`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)
open Percolator.Oracle.Rec (Adapter)

theorem makePrices_safe (signer : PdaSigner (Fin MakePrices.count)) (now : UInt64) : (makePrices signer now).toUpdateN.Safe :=
  (makePrices signer now).toVerifiedHandlerN.safe (tSpecs := fun _ => Pool.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => Pool.set_fits _ _ (by decide))

theorem makePrices_bounded (signer : PdaSigner (Fin MakePrices.count)) (now : UInt64) : (makePrices signer now).toUpdateN.Bounded := by
  refine (makePrices signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) ?_
  · revert p
    simp only [makePrices, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [makePrices, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.2.1.minSize (by decide))
  have h2 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  svm_query_bounds [makePrices, DslPubkeyQuery.keyIsZero, DslPubkeyQuery.readKey]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ h2; decide)
    | trace_state

abbrev makePricesGate := (signsAs MakePrices.pool).storedBump MakePrices.pool Pool.bumpOff
/-- A handler that ends with a signed call is the library's form of it. -/
theorem signed_form {k n : Nat} {len : UInt64} {α β : Type} (gate : PdaGate (Fin n))
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β) (dup : UInt64)
    (owned : gate.seeds.prog = .program) (unsigned : ∀ a slot b, call.signer a slot b = none)
    (after : ∀ s now, (h s now).after = call.toAfterSigned s) : Handler.entryPda gate h dup owned =
      Handler.signedEntryWith gate (fun s n => (h s n).toVerifiedHandlerN) call always dup owned unsigned := by
  unfold Handler.signedEntryWith
  have same : h = fun s now => { (h s now).toVerifiedHandlerN with
      after := fun a slot b p => if always a slot b then call.toAfterSigned s a slot b p else pure () } := by
    funext s now
    simp only [always, ite_true]
    rw [← after s now]
  exact congrArg (fun g => Handler.entryPda gate g dup owned) same

theorem prices_unsigned (a : PricesSeen) (slot : UInt64) (b : Unit) : pricesCall.signer a slot b = none := by
  unfold pricesCall BoundCpiSpecExt.unsigned
  rfl

theorem prices_after (s : PdaSigner (Fin MakePrices.count)) (now : UInt64) :
    (makePrices s now).after = pricesCall.toAfterSigned s := by
  unfold makePrices
  rfl

theorem makePrices_row : ((5 : UInt8), CheckedDispatch.exactly MakePrices.count
    (Handler.signedEntryWith makePricesGate (fun s n => (makePrices s n).toVerifiedHandlerN) pricesCall always E.aliased
      (by rfl) prices_unsigned)) ∈ rows := by
  have same : makePricesEntry = CheckedDispatch.exactly MakePrices.count
      (Handler.entryPda makePricesGate makePrices E.aliased) := by
    funext input
    unfold makePricesEntry
    refine congrArg (fun e => CheckedDispatch.exactly MakePrices.count e _ input) (funext fun i => ?_)
    -- `exact DslEvent.verifiedBody_eq _ _`, written out: the elaborator is too slow here. The kernel checks it as usual.
    run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let args := (← Lean.instantiateMVars (← goal.getType)).appFn!.appArg!.headBeta.consumeMData.getAppArgs
      goal.assign (Lean.mkAppN (Lean.mkConst ``DslEvent.verifiedBody_eq) args)
  rw [← signed_form makePricesGate makePrices pricesCall E.aliased (by rfl) prices_unsigned prices_after, ← same]
  simp [rows]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem makePrices_sized : Handler.WellSized (pricesCall) where
  ixAligned := by decide
  ixFits _ _ _ := by simp only [pricesCall, BoundCpiSpecExt.unsigned, key, noKey, IxBytes.byteLen, IxBytes.u8, IxBytes.u64, IxBytes.nil, ixAtomsByteLen, IxAtom.byteLen]; decide
  aligned := by decide
  sized _ _ _ := by change 40 + 72 * 2 ≤ _; decide
  room _ _ _ := by
    change _ + _ + 0 + _ ≤ _
    decide

/-- **What every successful `MakePrices` on the deployed dispatcher did.** It works once. The price can only come from
Pyth's SOL/USD account through toly's oracle program, for this market, plain: no average, and no old or vague price. -/
structure MakePricesDid (d : Attempt dispatch 5 MakePrices.count) : Prop where
  pool : IsRecord (d.c.acctOrEmpty (d.key MakePrices.pool)) d.pid Pool.size Pool.marker
  once : (Pool.readBytes (d.c.acctOrEmpty (d.key MakePrices.pool)).data).quote = ⟨0, 0, 0, 0⟩
  market : (Pool.readBytes (d.c.acctOrEmpty (d.key MakePrices.pool)).data).market = d.key MakePrices.mkt
  oracle : (d.c.acctOrEmpty (d.key MakePrices.adapter)).owner = ORACLE
  ofMarket : (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).market = d.key MakePrices.mkt
  pyth : (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).feedAccount = FEED ∧ (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).feedId = FEED_ID
  plain : (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).feedType = 1 ∧ (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).flags = 2 ∧ (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).ewmaAlphaBps = 0
  fresh : (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).maxFeedAge ≤ MAX_FEED_AGE ∧ (Percolator.Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key MakePrices.adapter)).data).maxConfBps ≤ MAX_FEED_CONF_BPS
  /-- One call, to PropAMM. Nobody signs it but the pool and whoever signed the transaction. -/
  call : ∃ made keys data, d.calls = [made] ∧ made.Is PROPAMM keys data
  signers : ∀ made ∈ d.calls, ∀ k w, made.hasAccount k w true → k ∈ d.sg ∨ k = d.key MakePrices.pool
  wrote : WroteBut d.c d.committed d.pid
    [(d.key MakePrices.pool, (Pool.set [.quote (d.key MakePrices.quote), .adapter (d.key MakePrices.adapter)]).words)]
    [d.key MakePrices.quote]

theorem makePrices_did (d : Attempt dispatch 5 MakePrices.count) (ok : d.ok) : MakePricesDid d := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, _, did⟩ := d.met_signed_with (fun s n => (makePrices s n).toVerifiedHandlerN)
    dispatch_rows makePrices_row (fun _ => makePrices_safe _ _) (fun _ => makePrices_bounded _ _) makePrices_sized ok
  obtain ⟨made, signers⟩ := did a b read plan
  have amm := made.program rfl _ rfl
  have sat0 := sat _ (.head _)
  simp (disch := first | rfl | decide) only [Pool.account, Pool.accountOf, Attempt.sat_record] at sat0
  svm_query_ok [makePrices, DslPubkeyQuery.keyIsZero, DslPubkeyQuery.readKey, DslPubkeyQuery.keyEqConst,
    Adapter.q.feedType, Adapter.q.flags, Adapter.q.maxFeedAge, Adapter.q.maxConfBps, Adapter.q.ewmaAlphaBps] at read
  obtain ⟨once, market, oracle, _, ofMarket, _, _, _, _, _, feed, type, flags, id, age, conf, average, _, _, eq⟩ := read
  subst eq
  obtain ⟨one, calls, is⟩ := made.called
  exact ⟨sat0.2.2, of_decide_eq_true once, of_decide_eq_true market, of_decide_eq_true oracle, of_decide_eq_true ofMarket,
    ⟨of_decide_eq_true feed, of_decide_eq_true id⟩, ⟨type, flags, average⟩, ⟨age, conf⟩, ⟨one, _, _, calls, amm ▸ is⟩, signers,
    made.wrote⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
