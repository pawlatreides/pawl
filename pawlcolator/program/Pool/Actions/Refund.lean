import Pool.Calls

/-! Op 2 `Withdraw`, before opening: the money comes back at once, one unit of USDC for each share. No wait, no price. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.Incentives (VaultReceipt)
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

accounts Refund := pool, receipt, owner, dest, mint, money, token

structure RefundSeen where
  amount : UInt64
  live : UInt64
  shares : UInt64

open Refund in
/-- Ix data: `[2, amount:u64]`. -/
@[inline] def refund (signer : PdaSigner (Fin Refund.count)) (_ : UInt64) :
    Handler 2 (Fin Refund.count) 9 RefundSeen Unit where
  targets := fun i => if i = 0 then pool else receipt
  specs := [(pool, Pool.account { writable := true }), (receipt, VaultReceipt.account { writable := true }),
    (owner, { signer := true }), (dest, { writable := true }), (money, { writable := true })]
  distinct := [(pool, receipt)]
  errAlias := E.aliased
  read := do
    check ((← Pool.q.isOpen pool) == 0) E.isOpen
    check (← same (Pool.q.money pool) (.account money)) E.account
    check (← keyEqConst (.account mint) USDC) E.money
    check (← same (VaultReceipt.q.vault receipt) (.account pool)) E.receipt
    check (← same (VaultReceipt.q.owner receipt) (.account owner)) E.receipt
    return { amount := ← arg 1, live := ← Pool.q.live pool, shares := ← VaultReceipt.q.shares receipt }
  compute := fun a _ => do
    Scalar.require (0 < a.amount && a.amount <= a.shares && a.amount <= a.live) E.amount
    return ()
  fields := fun i a _ _ => if i = 0 then Pool.set [.live (a.live - a.amount)] else
    VaultReceipt.set [.shares (a.shares - a.amount), .minShares (a.shares - a.amount)]
  after := (usdcCall token money mint dest pool fun a _ => a.amount).toAfterSigned signer
  event := fun a _ _ => ⟨2, a.amount, a.live - a.amount, 0, 0⟩

def refundEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Refund.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs Refund.pool).storedBump Refund.pool Pool.bumpOff) refund E.aliased
      (input := input))) (input := input)
end Pawlcolator
