import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.SignedHandlerForm
import Percolator.Records
import Pool.Records

/-! What several actions share: the pool's address as a signer, and the token call. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
variable {ι α β : Type}

/-- The pool at the one address of the market it stores. -/
@[inline] def signsAs (pool : ι) : PdaCheck ι where
  tag := TAG_POOL
  seed1 := .key (.field pool Pool.marketOff)
  account := pool

/-- SPL Token `TransferChecked` of USDC. -/
@[inline] def usdcCall (token src mint dst auth : ι) (amount : α → β → UInt64) : BoundCpiSpecExt ι α β :=
  .unsigned (.const splTokenProgId) token 328 16
    (fun a _ b => .u8 12 <| .u64 (amount a b) <| .u8 6 .nil)
    (fun _ _ _ => .cons src true false <| .cons mint false false <| .cons dst true false <| .cons auth false true .nil)
    E.program

/-- An address as instruction data. -/
@[inline, dsl_unroll] def key (k : Pubkey) (next : IxBytes) : IxBytes :=
  .u64 k.w0 <| .u64 k.w1 <| .u64 k.w2 <| .u64 k.w3 next
@[inline, dsl_unroll] def noKey (next : IxBytes) : IxBytes := .u64 0 <| .u64 0 <| .u64 0 <| .u64 0 next
end Pawlcolator
