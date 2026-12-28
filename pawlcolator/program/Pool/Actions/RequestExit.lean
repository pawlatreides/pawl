import Pool.Calls

/-! Op 9 `RequestExit`: asks to leave with some shares, and starts the wait. The shares still carry gains and losses. A new
request replaces the old one and waits anew. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Incentives (VaultReceipt)

accounts RequestExit := pool, receipt, owner

open RequestExit in
/-- Ix data: `[9, shares:u64]`. -/
@[inline] def requestExit (_ : UInt64) : Handler 1 (Fin RequestExit.count) 9 UInt64 UInt64 where
  targets := fun _ => receipt
  specs := [(pool, Pool.account {}), (receipt, VaultReceipt.account { writable := true }), (owner, { signer := true })]
  errAlias := E.aliased
  read := do
    check ((← Pool.q.isOpen pool) == 1) E.isOpen
    check (← same (VaultReceipt.q.vault receipt) (.account pool)) E.receipt
    check (← same (VaultReceipt.q.owner receipt) (.account owner)) E.receipt
    let shares ← arg 1
    check (0 < shares && shares <= (← VaultReceipt.q.shares receipt)) E.amount
    return shares
  compute := fun _ slot => Scalar.add slot WAIT
  fields := fun _ shares slot ready => VaultReceipt.set
    [.pendingWithdrawShares shares, .withdrawUnlockSlot ready, .withdrawRequestSlot slot]
  event := fun shares _ ready => ⟨9, shares, ready, 0, 0⟩

def requestExitEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly requestExit LeanSVM.getClockSlot E.aliased input
end Pawlcolator
