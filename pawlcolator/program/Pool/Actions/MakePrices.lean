import Percolator.Oracle.Records
import Percolator.PropAmm.Records
import Pool.Calls

/-! Op 5 `MakePrices`: anybody, once for each pool, in the transaction of `SetUp`. The pool gets its prices in PropAMM, and
owns them. No action changes them later. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Rec (Market)
open Percolator.Oracle.Rec (Adapter)

accounts MakePrices := pool, mkt, quote, adapter, propamm

structure PricesSeen where
  marketId : UInt64
  quote : Pubkey
  adapter : Pubkey

open MakePrices

/-- PropAMM op 0: the pool owns the prices. They are for this market only, with this adapter only. -/
@[inline] def pricesCall : BoundCpiSpecExt (Fin MakePrices.count) PricesSeen Unit :=
  .unsigned (.const PROPAMM) propamm 184 408
    (fun v _ _ => .u8 0 <| .u8 0 <| .u8 1 <| .u8 0 <| .u64 HALF_SPREAD_BPS <| .u64 0 <| .u64 MAX_FILL <|
      .u64 v.marketId <| .u64 0 <| .u64 0 <| .u64 0 <| .u64 0 <| .u64 0 <| .u64 0 <| .u64 0 <|
      .u64 QUOTE_AGE <| .u64 QUOTE_CONF_BPS <| .u64 STALE_CENTI_BPS <| key ORACLE <| key v.adapter <|
      noKey <| noKey <| noKey <| noKey <| noKey <| noKey <| noKey .nil)
    (fun _ _ _ => .cons quote true true <| .cons pool false true .nil) E.program

/-- Ix data: `[5]`. `quote` is a new, empty account of PropAMM, and signs. -/
@[inline] def makePrices (signer : PdaSigner (Fin MakePrices.count)) (_ : UInt64) :
    Handler 1 (Fin MakePrices.count) 1 PricesSeen Unit where
  targets := fun _ => pool
  specs := [(pool, Pool.account { writable := true }), (quote, { signer := true, writable := true }),
    (mkt, { minSize := Market.size }),
    (adapter, { minSize := Adapter.size, exactSize := some Adapter.size, tag := some (0, Adapter.marker),
                errTag := E.price })]
  errAlias := E.aliased
  read := do
    check (← keyIsZero (Pool.q.quote pool)) E.isOpen
    -- `SetUp` checked this market
    check (← same (Pool.q.market pool) (.account mkt)) E.account
    -- the price comes from Pyth's SOL account
    check (← keyEqConst (.owner adapter) ORACLE) E.price
    check (← keyEqConst (Adapter.q.percProg adapter) CORE) E.price
    check (← same (Adapter.q.market adapter) (.account mkt)) E.price
    check ((← Adapter.q.marketId adapter) == (← Market.q.marketId mkt)) E.price
    check (← keyEqConst (Adapter.q.feedAccount adapter) FEED) E.price
    -- plain SOL/USD: no second feed, no average, and no old or vague prices
    check ((← Adapter.q.feedType adapter) == 1) E.price
    check ((← Adapter.q.flags adapter) == 2) E.price
    check (← keyEqConst (Adapter.q.feedId adapter) FEED_ID) E.price
    check ((← Adapter.q.maxFeedAge adapter) <= MAX_FEED_AGE) E.price
    check ((← Adapter.q.maxConfBps adapter) <= MAX_FEED_CONF_BPS) E.price
    check ((← Adapter.q.ewmaAlphaBps adapter) == 0) E.price
    return { marketId := ← Market.q.marketId mkt, quote := ← readKey quote, adapter := ← readKey adapter }
  compute := fun _ _ => Pure.pure ()
  fields := fun _ a _ _ => Pool.set [.quote a.quote, .adapter a.adapter]
  after := pricesCall.toAfterSigned signer
  event := fun a _ _ => ⟨5, a.marketId, 0, 0, 0⟩

def makePricesEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly MakePrices.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs MakePrices.pool).storedBump MakePrices.pool Pool.bumpOff) makePrices E.aliased
      (input := input))) (input := input)
end Pawlcolator
