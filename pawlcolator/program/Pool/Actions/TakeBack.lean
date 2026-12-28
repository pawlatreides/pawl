import Pool.Calls

/-! Op 8 `TakeBack`: a deposit that nobody settled in its window comes back in full. It needs no price, no market and no
engine. The account is blank afterwards. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Incentives (VaultReceipt)

accounts TakeBack := pool, join, owner, dest, mint, money, token

structure TakeBackSeen where
  amount : UInt64
  ready : UInt64

open TakeBack in
/-- Ix data: `[8]`. -/
@[inline] def takeBack (signer : PdaSigner (Fin TakeBack.count)) (_ : UInt64) :
    Handler 1 (Fin TakeBack.count) 1 TakeBackSeen Unit where
  targets := fun _ => join
  specs := [(pool, Pool.account {}), (join, Join.accountOf VaultReceipt.size { writable := true }),
    (owner, { signer := true }), (dest, { writable := true }), (money, { writable := true })]
  errAlias := E.aliased
  read := do
    check (← same (Join.q.vault join) (.account pool)) E.receipt
    check (← same (Join.q.owner join) (.account owner)) E.receipt
    check (← same (Pool.q.money pool) (.account money)) E.account
    check (← keyEqConst (.account mint) USDC) E.money
    return { amount := ← Join.q.amount join, ready := ← Join.q.ready join }
  compute := fun a slot => do
    let last ← Scalar.add a.ready WINDOW
    Scalar.require (last < slot) E.late
    return ()
  fields := fun _ _ _ _ => Writes.put 0 0 <| Join.set [.amount 0, .atLeast 0, .ready 0]
  after := (usdcCall token money mint dest pool fun a _ => a.amount).toAfterSigned signer
  event := fun a _ _ => ⟨8, a.amount, 0, 0, 0⟩

def takeBackEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly TakeBack.count (fun input =>
    unroll_entry (Handler.entryPda ((signsAs TakeBack.pool).storedBump TakeBack.pool Pool.bumpOff) takeBack E.aliased
      (input := input))) (input := input)
end Pawlcolator
