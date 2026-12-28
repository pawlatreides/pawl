import Pool.Calls

/-! Op 0 `SetUp`: anybody, once for each market. It takes the market only with the terms of `Pool.Constants`, and makes the
pool. `MakePortfolio` and `MakePrices` go into the same transaction. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Rec (Market Dex)

accounts SetUp := pool, payer, mkt, dex, money, mint, core, sys

structure SetUpSeen where
  marketId : UInt64
  market : Pubkey
  dex : Pubkey
  money : Pubkey

open SetUp

@[inline] def newPool : CreateCall (Fin SetUp.count) SetUpSeen Unit where
  address := { tag := TAG_POOL, seed1 := .account mkt, account := pool }
  payer := payer
  system := sys
  size := Pool.size
  contents := fun v _ _ bump => Pool.init
    { bump, isOpen := 0, reserved := 0, live := 0, market := v.market, dex := v.dex,
      portfolio := ⟨0, 0, 0, 0⟩, money := v.money, quote := ⟨0, 0, 0, 0⟩,
      adapter := ⟨0, 0, 0, 0⟩ }

/-- Ix data: `[0]`. -/
@[inline] def setUp (_ : UInt64) : VerifiedHandlerN 0 (Fin SetUp.count) 1 SetUpSeen Unit where
  targets := nofun
  specs := [(pool, { writable := true }), (payer, { signer := true, writable := true }),
    (mkt, { owner := .account core, minSize := Market.size, exactSize := some Market.size,
            tag := some (0, Market.marker), errTag := E.market }),
    (dex, { owner := .account core, minSize := Dex.size, exactSize := some Dex.size,
            tag := some (0, Dex.marker), errTag := E.market }),
    (money, { minSize := 165, exactSize := some 165 })]
  errAlias := E.aliased
  read := do
    check (← keyEqConst (.account core) CORE) E.program
    -- the market and its terms
    check (← same (Market.q.dex mkt) (.account dex)) E.market
    check ((← Market.q.status mkt) == Percolator.STATUS_ACTIVE) E.market
    check ((← Market.q.imBps mkt) == IM_BPS) E.market
    check ((← Market.q.mmBps mkt) == MM_BPS) E.market
    check ((← Market.q.liqFeeBps mkt) == LIQ_FEE_BPS) E.market
    check ((← Market.q.tradeFeeBps mkt) == TRADE_FEE_BPS) E.market
    check ((← Market.q.maxMoveBps mkt) == MAX_MOVE_BPS) E.market
    check ((← Market.q.minMm mkt) == MIN_MM) E.market
    check ((← Market.q.maxStaleness mkt) == MAX_STALENESS) E.market
    check ((← Market.q.maxFrontBps mkt) == MAX_FRONT_BPS) E.market
    check ((← Market.q.maxOi mkt) <= MAX_OI) E.market
    check ((← Market.q.fundingCfg mkt) == FUNDING) E.market
    -- the pool's own account: classic SPL Token, USDC, empty, nobody else can move or close it
    check (← keyEqConst (.account mint) USDC) E.money
    check (← same (Dex.q.quoteMint dex) (.account mint)) E.money
    check (← keyEqConst (.owner money) splTokenProgId) E.money
    check (← same (.field money 0) (.account mint)) E.money
    check (← same (.field money 32) (.account pool)) E.money
    check ((← word money 64) == 0) E.money
    check ((← tag money 72) == 0) E.money
    check ((← byte money 108) == 1) E.money
    check ((← tag money 129) == 0) E.money
    return { marketId := ← Market.q.marketId mkt, market := ← readKey mkt, dex := ← readKey dex,
             money := ← readKey money }
  compute := fun _ _ => Pure.pure ()
  fields := nofun
  event := fun v _ _ => ⟨0, v.marketId, 0, 0, 0⟩

def setUpEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly SetUp.count (fun input =>
    unroll_entry (Handler.createEntry newPool setUp E.aliased input)) (input := input)
end Pawlcolator
