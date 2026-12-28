import Pool.Calls

/-! Op 1 `Deposit`, before opening: one share for each unit of USDC, at once. After opening there is `Join`. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.Incentives (VaultReceipt)
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt

accounts Deposit := pool, receipt, owner, source, mint, money, token

structure DepositSeen where
  amount : UInt64
  live : UInt64
  shares : UInt64
  pool : Pubkey
  owner : Pubkey

structure DepositPlan where
  live : UInt64
  shares : UInt64

open Deposit in
/-- Ix data: `[1, amount:u64]`. An unused receipt also signs, so nobody can take it first. -/
@[inline] def deposit (_ : UInt64) : Handler 2 (Fin Deposit.count) 9 DepositSeen DepositPlan where
  targets := fun i => if i = 0 then pool else receipt
  specs := [(pool, Pool.account { writable := true }),
    (receipt, { writable := true, owner := .program, minSize := VaultReceipt.size, exactSize := some VaultReceipt.size }),
    (owner, { signer := true }), (source, { writable := true }), (money, { writable := true })]
  distinct := [(pool, receipt)]
  errAlias := E.aliased
  read := do
    check ((← Pool.q.isOpen pool) == 0) E.isOpen
    -- the set-up is complete, so nobody can open this pool without prices
    check (!(← keyIsZero (Pool.q.portfolio pool)) && !(← keyIsZero (Pool.q.quote pool))) E.isOpen
    check (← same (Pool.q.money pool) (.account money)) E.account
    check (← keyEqConst (.account mint) USDC) E.money
    let shares ← VaultReceipt.q.shares receipt
    let marker ← tag receipt 0
    branch (marker == 0)
      (do
        check (← signer receipt) Err.missingRequiredSignature
        check (shares == 0) E.receipt)
      (do
        check (marker == VaultReceipt.marker) E.receipt
        check (← same (VaultReceipt.q.vault receipt) (.account pool)) E.receipt
        check (← same (VaultReceipt.q.owner receipt) (.account owner)) E.receipt)
    let amount ← arg 1
    check (amount > 0) E.amount
    return { amount, live := ← Pool.q.live pool, shares, 
             pool := ← readKey pool, owner := ← readKey owner }
  compute := fun a _ => do
    let live ← Scalar.add a.live a.amount
    Scalar.require (live <= TARGET) E.target
    let shares ← Scalar.add a.shares a.amount
    return { live, shares }
  fields := fun i a slot b => if i = 0 then Pool.set [.live b.live] else
    VaultReceipt.set [.header, .vault a.pool, .owner a.owner, .shares b.shares, .lastDepositSlot slot,
      .startSlot slot, .minShares b.shares]
  after := (usdcCall token source mint money owner fun a _ => a.amount).toAfter
  event := fun a _ b => ⟨1, a.amount, b.live, 0, 0⟩

def depositEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly deposit LeanSVM.getClockSlot E.aliased input
end Pawlcolator
