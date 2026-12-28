import Pool.Calls

/-! Op 3 `Open`: anybody, once, when exactly the target is in. The money moves into the pool's portfolio, and PropAMM may
trade for it from then on. The market must be alive: money in a dead one comes back only after a wait. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

accounts Open := pool, dex, portfolio, money, mint, vault, quote, token, core, mkt

open Percolator.Rec (Market)

structure OpenSeen where
  bump : UInt8
  markSlot : UInt64

open Open in
/-- Core op 6: the target goes from the pool's own account into its portfolio. -/
@[inline] def payIn : BoundCpiSpecExt (Fin Open.count) OpenSeen Unit :=
  .unsigned (.const CORE) core 544 16
    (fun _ _ _ => .u8 Percolator.IxOp.depositCollateral <| .u64 TARGET .nil)
    (fun _ _ _ => .cons dex false false <| .cons portfolio true false <| .cons pool false true <|
      .cons money true false <| .cons mint false false <| .cons vault true false <| .cons token false false .nil)
    E.program

open Open in
/-- Core op 22: PropAMM, with the pool's own prices, may trade for the portfolio. -/
@[inline] def startQuoting : BoundCpiSpecExt (Fin Open.count) OpenSeen Unit :=
  .unsigned (.const CORE) core 256 8 (fun _ _ _ => .u8 Percolator.IxOp.setPortfolioMatcher .nil)
    (fun _ _ _ => .cons portfolio true false <| .cons pool false true <| .cons quote false false .nil) E.program

open Open in
/-- Ix data: `[3]`. -/
@[inline] def openPool (signer : PdaSigner (Fin Open.count)) (_ : UInt64) :
    Handler 1 (Fin Open.count) 1 OpenSeen Unit where
  targets := fun _ => pool
  specs := [(pool, Pool.account { writable := true }), (portfolio, { writable := true }), (money, { writable := true }),
    (vault, { writable := true }), (mkt, { minSize := Market.size })]
  errAlias := E.aliased
  read := do
    check ((← Pool.q.isOpen pool) == 0) E.isOpen
    check ((← Pool.q.live pool) == TARGET) E.target
    check (← same (Pool.q.dex pool) (.account dex)) E.account
    check (← same (Pool.q.portfolio pool) (.account portfolio)) E.account
    check (← same (Pool.q.money pool) (.account money)) E.account
    -- never empty: `Deposit` waits until it is set, and without deposits there is no target
    check (← same (Pool.q.quote pool) (.account quote)) E.account
    check (← same (Pool.q.market pool) (.account mkt)) E.account
    check ((← Market.q.status mkt) == Percolator.STATUS_ACTIVE) E.market
    check (← keyEqConst (.account token) splTokenProgId) E.program
    return { bump := ← Pool.q.bump pool, markSlot := ← Market.q.lastOracleSlot mkt }
  compute := fun a slot => Scalar.require (slot - a.markSlot <= MAX_AGE) E.stale
  fields := fun _ a _ _ => Pool.set [.header a.bump 1 0]
  after := fun a slot b p => payIn.toAfterSigned signer a slot b p >>= fun _ =>
    startQuoting.toAfterSigned signer a slot b p
  event := fun _ slot _ => ⟨3, TARGET, slot, 0, 0⟩

def openEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Open.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs Open.pool).storedBump Open.pool Pool.bumpOff) openPool E.aliased
      (input := input))) (input := input)
end Pawlcolator
