import Proofs.Math
import Proofs.Records
set_option autoImplicit false
namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator.Incentives (VaultReceipt)
open Percolator.Rec (Portfolio)

theorem two_safe {n : Nat} {len : UInt64} {α β : Type} (h : Handler 2 (Fin n) len α β) 
    {p r : Fin n} {ps rs : AccountSpec (Fin n)}
    (tp : h.targets 0 = p) (tr : h.targets 1 = r) (mp : (p, ps) ∈ h.specs) (mr : (r, rs) ∈ h.specs)
    (ap : (p, r) ∈ h.distinct) (wp : ps.writable = true) (wr : rs.writable = true)
    (op : ps.owner = .program) (or_ : rs.owner = .program)
    (fp : ∀ v s b, HandlerContract.Contract.Fits ps.minSize.toNat (h.fields 0 v s b).words)
    (fr : ∀ v s b, HandlerContract.Contract.Fits rs.minSize.toNat (h.fields 1 v s b).words) : h.toUpdateN.Safe := by
  refine h.toVerifiedHandlerN.safe (tSpecs := fun i => if i = 0 then ps else rs) ?_ ?_ ?_ ?_ ?_
  · intro i j ne
    match i, j with
    | 0, 0 => exact absurd rfl ne
    | 1, 1 => exact absurd rfl ne
    | 0, 1 => exact .inl (tp ▸ tr ▸ ap)
    | 1, 0 => exact .inr (tp ▸ tr ▸ ap)
  · intro i
    match i with
    | 0 => exact tp ▸ mp
    | 1 => exact tr ▸ mr
  · intro i
    match i with
    | 0 => exact wp
    | 1 => exact wr
  · intro i
    match i with
    | 0 => exact op
    | 1 => exact or_
  · intro _ a slot b _ _ _ _ _ i
    match i with
    | 0 => exact fp a slot b
    | 1 => exact fr a slot b
abbrev always {α β : Type} : α → UInt64 → β → Bool := fun _ _ _ => true
theorem sum_ok {ι : Type} {l : Nat} {x : Query.Inputs ι} {u v r : UInt64} (h : (add u v : Query ι l UInt64).eval x = .ok r) :
    r.toNat = u.toNat + v.toNat := add_ok h
end Pawlcolator.Proofs
