import Pool.Price

/-! Op 10 `Exit`: pays shares whose wait is over, with their part of the pool's money. Unpaid gains stay for the others.
Core refuses it if the portfolio is not refreshed, or if the open trades need the money. A part can be taken then.
Leavers must not leave their part of the risk to the others, so `CUSHION` times the needed money stays.
With no position left the pool is only cash. Then no price is asked for, and the market account may even be gone. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Market Portfolio)

accounts Exit := pool, receipt, owner, portfolio, mkt, adapter, dex, dest, mint, vault, token, core, clock

structure ExitSeen where
  shares : UInt64
  least : UInt64
  held : UInt64
  pending : UInt64
  ready : UInt64
  live : UInt64
  cash : UInt64
  oldMin : UInt64
  /-- What Core asks for before a trade may open: a third of the open trades. -/
  needed : UInt64
  /-- No position is left. -/
  flat : Bool
  prices : Prices

/-- Core op 7, to any USDC account that the owner names. -/
@[inline] def exitCall : BoundCpiSpecExt (Fin Exit.count) ExitSeen UInt64 :=
  .unsigned (.const CORE) Exit.core 616 72
    (fun _ _ pay => .u8 Percolator.IxOp.withdrawCollateral <| .u64 pay .nil)
    (fun _ _ _ => .cons Exit.dex false false <| .cons Exit.portfolio true false <| .cons Exit.pool false true <|
      .cons Exit.dest true false <| .cons Exit.mint false false <| .cons Exit.vault true false <|
      .cons Exit.token false false <| .cons Exit.mkt false false .nil)
    E.program

open Exit in
/-- Ix data: `[10, shares:u64, least:u64]`. -/
@[inline] def exit (signer : PdaSigner (Fin Exit.count)) (_ : UInt64) :
    Handler 2 (Fin Exit.count) 17 ExitSeen UInt64 where
  targets := fun i => if i = 0 then pool else receipt
  specs := [(pool, Pool.account { writable := true }), (receipt, VaultReceipt.account { writable := true }),
    (owner, { signer := true }), (portfolio, { writable := true, minSize := Portfolio.accountSize }),
    (dest, { writable := true }), (vault, { writable := true })]
  distinct := [(pool, receipt)]
  errAlias := E.aliased
  read := do
    check ((← Pool.q.isOpen pool) == 1) E.isOpen
    check (← same (VaultReceipt.q.vault receipt) (.account pool)) E.receipt
    check (← same (VaultReceipt.q.owner receipt) (.account owner)) E.receipt
    check (← same (Pool.q.portfolio pool) (.account portfolio)) E.account
    check (← same (Pool.q.market pool) (.account mkt)) E.account
    check (← same (Pool.q.adapter pool) (.account adapter)) E.account
    let flat := (← Portfolio.q.totalMm portfolio) == 0
    let prices ← branch flat (return ⟨0, 0, 0, 0, 0, 0⟩) (do
      check ((← size mkt) == Market.size) E.market
      check ((← size adapter) == Percolator.Oracle.Rec.Adapter.size) E.market
      readPrices mkt adapter clock)
    let cash ← add (← Portfolio.q.capital portfolio) (← Portfolio.q.totalLockedMm portfolio)
    return { shares := ← arg 1, least := ← arg 9, held := ← VaultReceipt.q.shares receipt,
             pending := ← VaultReceipt.q.pendingWithdrawShares receipt,
             ready := ← VaultReceipt.q.withdrawUnlockSlot receipt, live := ← Pool.q.live pool, cash,
             oldMin := ← VaultReceipt.q.minShares receipt, flat, prices,
             needed := ← Portfolio.q.totalIm portfolio }
  compute := fun a slot => do
    Scalar.require (0 < a.shares && a.shares <= a.pending && a.shares <= a.held && a.shares <= a.live) E.amount
    Scalar.require (a.ready <= slot) E.early
    Scalar.require (slot - a.ready <= WINDOW) E.late
    Scalar.when (!a.flat) (priceOk a.prices slot)
    let pay ← Scalar.mulDiv a.cash a.shares a.live
    Scalar.require (0 < pay && a.least <= pay) E.least
    let keep ← Scalar.mulDiv a.needed CUSHION 1
    Scalar.require (keep <= a.cash - pay) E.cushion
    return pay
  fields := fun i a _ _ => if i = 0 then Pool.set [.live (a.live - a.shares)] else
    let left := a.held - a.shares
    VaultReceipt.set [.shares left, .pendingWithdrawShares (a.pending - a.shares),
      .minShares (if a.oldMin <= left then a.oldMin else left)]
  after := exitCall.toAfterSigned signer
  event := fun a _ pay => ⟨10, a.shares, pay, a.live - a.shares, a.cash⟩

def exitEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Exit.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs Exit.pool).storedBump Exit.pool Pool.bumpOff) exit E.aliased
      (input := input))) (input := input)
end Pawlcolator
