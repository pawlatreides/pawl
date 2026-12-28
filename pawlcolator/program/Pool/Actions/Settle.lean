import Pool.Price

/-! Op 7 `Settle`: anybody, once the wait of a deposit is over. The money moves into the pool's portfolio, and the waiting
deposit becomes a receipt. Core's `refresh` of the portfolio goes first in the transaction: this action checks it. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Market Portfolio Leg)

accounts Settle := pool, join, portfolio, mkt, adapter, dex, money, mint, vault, token, core, clock

structure SettleSeen where
  amount : UInt64
  atLeast : UInt64
  ready : UInt64
  live : UInt64
  /-- What a newcomer pays for: the pool's money and its unpaid gains. -/
  value : UInt64
  prices : Prices

structure SettlePlan where
  live : UInt64
  shares : UInt64

/-- Core op 6: the waiting money goes from the pool's own account into its portfolio. -/
@[inline] def settleCall : BoundCpiSpecExt (Fin Settle.count) SettleSeen SettlePlan :=
  .unsigned (.const CORE) Settle.core 544 72
    (fun a _ _ => .u8 Percolator.IxOp.depositCollateral <| .u64 a.amount .nil)
    (fun _ _ _ => .cons Settle.dex false false <| .cons Settle.portfolio true false <| .cons Settle.pool false true <|
      .cons Settle.money true false <| .cons Settle.mint false false <| .cons Settle.vault true false <|
      .cons Settle.token false false .nil)
    E.program

/-- No position in place `j` of the portfolio. The pool trades one market, so only place 0 is ever used. -/
@[inline] def emptyPlace {ι : Type} {l : Nat} (portfolio : ι) (j : UInt64) : Query ι l Unit := do
  check ((← byte portfolio (Portfolio.placeOff j)) == 0) E.stale

open Settle in
/-- Ix data: `[7]`. -/
@[inline] def settle (signer : PdaSigner (Fin Settle.count)) (_ : UInt64) :
    Handler 2 (Fin Settle.count) 1 SettleSeen SettlePlan where
  targets := fun i => if i = 0 then pool else join
  specs := [(pool, Pool.account { writable := true }), (join, Join.accountOf VaultReceipt.size { writable := true }),
    (portfolio, { writable := true, minSize := Portfolio.accountSize }),
    (mkt, { owner := .account core, minSize := Market.size, exactSize := some Market.size,
            errOwner := E.market, errSize := E.market }),
    (adapter, { minSize := Percolator.Oracle.Rec.Adapter.size }), (money, { writable := true }),
    (vault, { writable := true })]
  distinct := [(pool, join)]
  errAlias := E.aliased
  read := do
    check (← same (Join.q.vault join) (.account pool)) E.receipt
    check (← same (Pool.q.portfolio pool) (.account portfolio)) E.account
    check (← same (Pool.q.market pool) (.account mkt)) E.account
    check (← same (Pool.q.adapter pool) (.account adapter)) E.account
    check (← same (Pool.q.money pool) (.account money)) E.account
    check ((← Market.q.status mkt) == Percolator.STATUS_ACTIVE) E.market
    -- the portfolio has seen the newest price: its one position is settled up to the market's index
    let start := Portfolio.placeOff 0
    let side ← byte portfolio (start + Leg.sideOff)
    let index ← word mkt (if side == Percolator.SIDE_LONG then Market.kLongOff else Market.kShortOff)
    -- (or has no trade in it any more, only an unpaid gain)
    check ((← byte portfolio (start + Leg.activeOff)) == 0 || (← word portfolio (start + Leg.rawBasisOff)) == 0 ||
      (← word portfolio (start + Leg.entryKOff)) == index) E.stale
    emptyPlace portfolio 1
    emptyPlace portfolio 2
    emptyPlace portfolio 3
    emptyPlace portfolio 4
    emptyPlace portfolio 5
    emptyPlace portfolio 6
    emptyPlace portfolio 7
    let cash ← add (← Portfolio.q.capital portfolio) (← Portfolio.q.totalLockedMm portfolio)
    let value ← add cash (← word portfolio (start + Leg.posPnlOff))
    return { amount := ← Join.q.amount join, atLeast := ← Join.q.atLeast join, ready := ← Join.q.ready join,
             live := ← Pool.q.live pool, value,
             prices := ← readPrices mkt adapter clock }
  compute := fun a slot => do
    Scalar.require (a.ready <= slot) E.early
    Scalar.require (slot - a.ready <= WINDOW) E.late
    priceOk a.prices slot
    let total ← Scalar.add a.value a.amount
    Scalar.require (total <= CAP) E.cap
    let shares ← Scalar.mulDiv a.amount a.live a.value
    Scalar.require (0 < shares && a.atLeast <= shares) E.least
    let live ← Scalar.add a.live shares
    return { live, shares }
  fields := fun i a slot b => if i = 0 then Pool.set [.live b.live] else
    -- pool and owner stay where they are: both records have them at the same place
    VaultReceipt.set [.header, .shares b.shares, .lastDepositSlot slot, .pendingWithdrawShares 0,
      .withdrawUnlockSlot 0, .startSlot slot, .withdrawRequestSlot 0, .exitCapPayout 0, .minShares b.shares,
      .cumShareSlots 0, .lastAccrualSlot 0]
  after := settleCall.toAfterSigned signer
  event := fun a _ b => ⟨7, a.amount, b.shares, b.live, a.value⟩

def settleEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Settle.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs Settle.pool).storedBump Settle.pool Pool.bumpOff) settle E.aliased
      (input := input))) (input := input)
end Pawlcolator
