import Percolator.Insurance.Impl.Records
import Percolator.Reward.Records
import Pool.Calls

/-! Op 4 `MakePortfolio`: anybody, once for each pool, in the transaction of `SetUp`. The pool gets its empty portfolio in
the engine, and owns it. It also checks where the market's money goes. The auction and the two buffer pools are toly's:
their set-up refuses a market that does not name them, so an account that exists proves that the market names it. One call for each action: the compiler does not certify this many checks with two calls. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

open Percolator.Reward.Rec (Reward)
open Percolator.Rec (Market)

accounts MakePortfolio := pool, dex, portfolio, core, mkt, auction, insurance, buffer

open MakePortfolio

/-- The shape of toly's buffer pools. `keyless` asks who owns them. -/
@[inline] def theirs : AccountSpec (Fin MakePortfolio.count) :=
  { minSize := Percolator.InsuranceModule.Rec.Pool.size, exactSize := some Percolator.InsuranceModule.Rec.Pool.size,
    tag := some (0, Percolator.InsuranceModule.Rec.Pool.marker), errSize := E.buffers, errTag := E.buffers }

/-- `i` is toly's pool without a key, of this kind, for this market. -/
@[inline] def keyless {l : Nat} (i : Fin MakePortfolio.count) (kind : UInt8) : Query (Fin MakePortfolio.count) l Unit := do
  check (← keyEqConst (.owner i) INSURANCE) E.buffers
  check ((← byte i Percolator.InsuranceModule.Rec.Pool.poolKindOff) == kind) E.buffers
  check (← same (.field i Percolator.InsuranceModule.Rec.Pool.marketOff) (.account mkt)) E.buffers
  check ((← word i Percolator.InsuranceModule.Rec.Pool.marketIdOff) == (← Market.q.marketId mkt)) E.buffers

/-- Core op 5: the pool owns an empty portfolio. -/
@[inline] def portfolioCall : BoundCpiSpecExt (Fin MakePortfolio.count) Pubkey Unit :=
  .unsigned (.const CORE) core 256 8 (fun _ _ _ => .u8 Percolator.IxOp.initPortfolio .nil)
    (fun _ _ _ => .cons dex false false <| .cons portfolio true true <| .cons pool false true .nil) E.program

/-- Ix data: `[4]`. `portfolio` is a new, empty account of the engine, and signs. -/
@[inline] def makePortfolio (signer : PdaSigner (Fin MakePortfolio.count)) (_ : UInt64) :
    Handler 1 (Fin MakePortfolio.count) 1 Pubkey Unit where
  targets := fun _ => pool
  specs := [(pool, Pool.account { writable := true }), (portfolio, { signer := true, writable := true }),
    (mkt, { minSize := Market.size }),
    (auction, { minSize := Reward.size, exactSize := some Reward.size, tag := some (0, Reward.marker),
                errSize := E.fees, errTag := E.fees }),
    (insurance, theirs), (buffer, theirs)]
  errAlias := E.aliased
  read := do
    check (← keyIsZero (Pool.q.portfolio pool)) E.isOpen
    check (← same (Pool.q.dex pool) (.account dex)) E.account
    check (← same (Pool.q.market pool) (.account mkt)) E.account
    check (← keyEqConst (.owner auction) REWARD) E.fees
    check (← same (Reward.q.market auction) (.account mkt)) E.fees
    check ((← Reward.q.marketId auction) == (← Market.q.marketId mkt)) E.fees
    check (← keyEqConst (Reward.q.targetMint auction) PAWL) E.fees
    keyless insurance 0
    keyless buffer 1
    readKey portfolio
  compute := fun _ _ => Pure.pure ()
  fields := fun _ portfolio _ _ => Pool.set [.portfolio portfolio]
  after := portfolioCall.toAfterSigned signer
  event := fun _ _ _ => ⟨4, 0, 0, 0, 0⟩

def makePortfolioEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly MakePortfolio.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs MakePortfolio.pool).storedBump MakePortfolio.pool Pool.bumpOff) makePortfolio E.aliased
      (input := input))) (input := input)
end Pawlcolator
