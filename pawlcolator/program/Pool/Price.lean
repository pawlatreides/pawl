import Percolator.Oracle.Records
import Pool.Calls

/-! What `Settle` and `Exit` ask of the price: the engine's and Pyth's are young, and close to each other. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator.Rec (Market)
open Percolator.Oracle.Rec (Adapter)

/-- The words that the price rule needs. -/
structure Prices where
  mark : UInt64
  markSlot : UInt64
  real : UInt64
  live : UInt64
  /-- When Pyth published `real`, and the time now, in seconds. -/
  published : UInt64
  now : UInt64

@[inline] def readPrices {ι : Type} {l : Nat} (mkt adapter clock : ι) : Query ι l Prices := do
  check (← keyEqConst (.account clock) CLOCK) E.account
  check (40 <= (← size clock)) E.account
  return { mark := ← Market.q.markPrice mkt, markSlot := ← Market.q.lastOracleSlot mkt,
           real := ← Adapter.q.basePrice adapter, live := ← Adapter.q.baseLive adapter,
           published := ← Adapter.q.baseTime adapter, now := ← word clock 32 }

/-- The engine's price is at most `MAX_AGE` slots old, Pyth published its own at most `MAX_PRICE_AGE` seconds ago, and they
differ by at most `MAX_GAP_BPS`. When somebody last looked at Pyth does not count: anybody can look at an old price again.
A slot from the future makes `slot - x` wrap to a huge number, which is refused too. -/
@[inline] def priceOk (p : Prices) (slot : UInt64) : Scalar Unit := do
  Scalar.require (p.live != 0 && slot - p.markSlot <= MAX_AGE && (p.now <= p.published || p.now - p.published <= MAX_PRICE_AGE)) E.stale
  let most ← Scalar.mulDiv p.real MAX_GAP_BPS 10_000
  Scalar.require ((if p.mark >= p.real then p.mark - p.real else p.real - p.mark) <= most) E.gap
end Pawlcolator
