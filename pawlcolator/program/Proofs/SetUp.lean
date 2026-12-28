import Proofs.Common
import LeanSVM.Verify.HandlerMeetsCreate

/-! Op 0 `SetUp`, as the deployed dispatcher runs it. -/
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio Market)

theorem setUp_safe (now : UInt64) : (setUp now).toUpdateN.Safe :=
  (setUp now).safe (tSpecs := nofun) nofun nofun nofun nofun (fun _ _ _ _ _ _ _ _ _ i => nomatch i)

theorem setUp_bounded (now : UInt64) : (setUp now).toUpdateN.Bounded := by
  refine (setUp now).bounded (fun p hp => ?_) ?_
  · revert p
    simp only [setUp, List.forall_mem_cons]
    decide
  intro x long sat _
  simp only [setUp, List.forall_mem_cons] at sat
  have h0 := UInt64.le_iff_toNat_le.mp (sat.2.2.1.minSize (by decide))
  have h1 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  have h2 := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.1.minSize (by decide))
  svm_query_bounds [setUp, DslPubkeyQuery.readKey]
  all_goals first
    | (refine Nat.le_trans ?_ h0; decide)
    | (refine Nat.le_trans ?_ h1; decide)
    | (refine Nat.le_trans ?_ h2; decide)
    | trace_state

theorem setUp_row : ((0 : UInt8), CheckedDispatch.exactly SetUp.count (Handler.createEntry newPool setUp E.aliased)) ∈ rows := by
  have same : setUpEntry = CheckedDispatch.exactly SetUp.count (Handler.createEntry newPool setUp E.aliased) := by
    funext input
    refine congrFun (congrArg (fun e => CheckedDispatch.exactly SetUp.count e) (funext fun i => ?_)) input
    exact DslEvent.verifiedBody_eq ..
  rw [← same]
  simp [rows]

/-- **What every successful `SetUp` on the deployed dispatcher did.** The market belongs to toly's Core and has exactly our
terms. The pool's own account is an empty USDC account of the classic token program, owned by the pool, with no delegate
and nobody who may close it. The pool is new, at the one address of its market, and starts closed and empty. -/
structure SetUpDid (d : Attempt dispatch 0 SetUp.count) (a : SetUpSeen) : Prop where
  core : d.key SetUp.core = CORE
  market : (d.c.acctOrEmpty (d.key SetUp.mkt)).owner = CORE
  dex : (d.c.acctOrEmpty (d.key SetUp.dex)).owner = CORE
  terms : let m := Percolator.Rec.Market.readBytes (d.c.acctOrEmpty (d.key SetUp.mkt)).data
    m.dex = d.key SetUp.dex ∧ m.status = Percolator.STATUS_ACTIVE ∧ m.imBps = IM_BPS ∧ m.mmBps = MM_BPS ∧
      m.liqFeeBps = LIQ_FEE_BPS ∧ m.tradeFeeBps = TRADE_FEE_BPS ∧ m.maxMoveBps = MAX_MOVE_BPS ∧ m.minMm = MIN_MM ∧
      m.maxStaleness = MAX_STALENESS ∧ m.maxFrontBps = MAX_FRONT_BPS ∧ m.maxOi ≤ MAX_OI ∧ m.fundingCfg = FUNDING
  usdc : d.key SetUp.mint = USDC
  money : let t := d.c.acctOrEmpty (d.key SetUp.money)
    t.owner = splTokenProgId ∧ byteArrayReadPubkey t.data 0 = USDC ∧ byteArrayReadPubkey t.data 32 = d.key SetUp.pool ∧
      byteArrayReadU64 t.data 64 = 0 ∧ byteArrayReadU32 t.data 72 = 0 ∧ byteArrayRead t.data 108 = 1 ∧
      byteArrayReadU32 t.data 129 = 0
  stored : a.market = d.key SetUp.mkt ∧ a.dex = d.key SetUp.dex ∧ a.money = d.key SetUp.money
  /-- The payer signed, and the new account at the pool's address holds `newPool.contents`: closed, no shares. -/
  made : d.AccountMade (setUp d.c.slot) newPool a ()

theorem setUp_did (d : Attempt dispatch 0 SetUp.count) (ok : d.ok) : ∃ a, SetUpDid d a := by
  obtain ⟨⟨_, _, sat, a, b, read, plan⟩, did⟩ := d.met_create setUp dispatch_rows setUp_row (setUp_safe _) (setUp_bounded _)
    nofun ok
  have made := did a b read plan
  have mine := (sat _ (.tail _ (.tail _ (.head _)))).owner
  have dexs := (sat _ (.tail _ (.tail _ (.tail _ (.head _))))).owner
  svm_query_ok [setUp, DslPubkeyQuery.readKey, DslPubkeyQuery.keyEqConst, Market.q.status, Market.q.imBps, Market.q.mmBps,
    Market.q.liqFeeBps, Market.q.tradeFeeBps, Market.q.maxMoveBps, Market.q.minMm, Market.q.maxStaleness,
    Market.q.maxFrontBps, Market.q.maxOi, Market.q.fundingCfg, Market.q.marketId] at read
  obtain ⟨core, dex, h1, h2, h3, h4, h5, h6, h7, h8, front, frontIs, h9, h10, h11, usdc, _, token, mint, owner, empty, delegate, state,
    closer, eq⟩ := read
  subst eq
  have h9 : (Market.readBytes (d.c.acctOrEmpty (d.key SetUp.mkt)).data).maxFrontBps = MAX_FRONT_BPS :=
    (Except.ok.inj frontIs).trans h9
  have core := of_decide_eq_true core
  have usdc := of_decide_eq_true usdc
  exact ⟨_, core, mine.trans core, dexs.trans core, ⟨of_decide_eq_true dex, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    usdc, ⟨of_decide_eq_true token, (of_decide_eq_true mint).trans usdc, of_decide_eq_true owner, empty, delegate, state,
    closer⟩, ⟨rfl, rfl, rfl⟩, made⟩
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
