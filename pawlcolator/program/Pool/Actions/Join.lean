import Pool.Calls

/-! Op 6 `Join`: a deposit after opening. The money waits in the pool's own account, where traders cannot reach it. No
shares yet: `Settle` gives them at the later price. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Incentives (VaultReceipt)

accounts MakeJoin := pool, join, owner, source, mint, money, token

structure JoinSeen where
  amount : UInt64
  atLeast : UInt64
  pool : Pubkey
  owner : Pubkey

open MakeJoin in
/-- Ix data: `[6, amount:u64, atLeast:u64]`. `join` is a new, empty account of this program, and signs. -/
@[inline] def makeJoin (_ : UInt64) : Handler 1 (Fin MakeJoin.count) 17 JoinSeen UInt64 where
  targets := fun _ => join
  specs := [(pool, Pool.account {}),
    (join, { signer := true, writable := true, owner := .program, minSize := VaultReceipt.size,
             exactSize := some VaultReceipt.size, tag := some (0, 0), errTag := E.receipt }),
    (owner, { signer := true }), (source, { writable := true }), (money, { writable := true })]
  errAlias := E.aliased
  read := do
    check ((← Pool.q.isOpen pool) == 1) E.isOpen
    check (← same (Pool.q.money pool) (.account money)) E.account
    check (← keyEqConst (.account mint) USDC) E.money
    let amount ← arg 1
    let atLeast ← arg 9
    check (amount > 0) E.amount
    check (atLeast > 0) E.least
    return { amount, atLeast, pool := ← readKey pool, owner := ← readKey owner }
  compute := fun _ slot => Scalar.add slot WAIT
  fields := fun _ a _ ready => Join.set
    [.header, .vault a.pool, .owner a.owner, .amount a.amount, .atLeast a.atLeast, .ready ready]
  after := (usdcCall token source mint money owner fun a _ => a.amount).toAfter
  event := fun a _ ready => ⟨6, a.amount, ready, 0, 0⟩

def makeJoinEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly makeJoin LeanSVM.getClockSlot E.aliased input
end Pawlcolator
