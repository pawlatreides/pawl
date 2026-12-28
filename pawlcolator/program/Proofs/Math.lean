import Pool
import LeanSVM.Verify.HandlerMeetsPda

/-! What the deployed calculations do: not a model, but the `compute` of the real actions in `Pool/Actions`. -/
set_option autoImplicit false

namespace Pawlcolator.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler

theorem add_ok {u v r : UInt64} (h : (Scalar.add u v).eval = .ok r) : r.toNat = u.toNat + v.toNat := by
  unfold Scalar.add at h
  obtain ⟨fit, eq⟩ := Query.succeeds_test.mp h
  rw [← eq, UInt64.toNat_add, Nat.mod_eq_of_lt fit]

theorem mulDiv_ok {u v w r : UInt64} (h : (Scalar.mulDiv u v w).eval = .ok r) :
    w ≠ 0 ∧ r.toNat = u.toNat * v.toNat / w.toNat := by
  unfold Scalar.mulDiv at h
  obtain ⟨⟨some_, fit⟩, eq⟩ := Query.succeeds_test.mp h
  exact ⟨some_, by rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit]⟩

theorem pos_of_ne {x : UInt64} (h : x ≠ 0) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun z => h (UInt64.toNat_inj.mp z)

/-- The price rule: the engine's price and Pyth's are young, and at most 0.1% apart. -/
structure FairPrice (p : Prices) (slot : UInt64) : Prop where
  engineYoung : slot - p.markSlot ≤ MAX_AGE
  pythYoung : p.now ≤ p.published ∨ p.now - p.published ≤ MAX_PRICE_AGE
  close : ((if p.mark ≥ p.real then p.mark - p.real else p.real - p.mark) : UInt64).toNat * 1000 ≤ p.real.toNat

theorem price_ok {p : Prices} {slot : UInt64} {u : Unit} (h : (priceOk p slot).eval = .ok u) : FairPrice p slot := by
  svm_query_ok [priceOk] at h
  obtain ⟨young, most, limit, close⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at young
  refine ⟨young.1.2, young.2, ?_⟩
  have limit := (mulDiv_ok limit).2
  have close := UInt64.le_iff_toNat_le.mp close
  change _ = _ * 10 / 10000 at limit
  omega

/-! ### `Exit` -/

/-- A paid exit: never more shares than asked for and held, only in its window, at a fair price unless the pool is flat,
for exactly the shares' part of the cash (rounded down), and with twice the needed money left behind. -/
structure ExitPaid (a : ExitSeen) (slot pay : UInt64) : Prop where
  some_ : 0 < a.shares.toNat
  asked : a.shares.toNat ≤ a.pending.toNat
  held : a.shares.toNat ≤ a.held.toNat
  live : a.shares.toNat ≤ a.live.toNat
  waited : a.ready.toNat ≤ slot.toNat
  inTime : slot - a.ready ≤ WINDOW
  price : a.flat = false → FairPrice a.prices slot
  least : a.least.toNat ≤ pay.toNat
  exact_ : pay.toNat = a.cash.toNat * a.shares.toNat / a.live.toNat
  covered : pay.toNat ≤ a.cash.toNat
  cushion : a.needed.toNat * 2 + pay.toNat ≤ a.cash.toNat

theorem exit_math {signer : PdaSigner (Fin Exit.count)} {now slot : UInt64} {a : ExitSeen} {pay : UInt64}
    (h : ((exit signer now).compute a slot).eval = .ok pay) : ExitPaid a slot pay := by
  have price : a.flat = false → FairPrice a.prices slot := by
    intro open_
    have h' := h
    svm_query_ok [exit] at h'
    obtain ⟨_, _, _, w, _⟩ := h'
    exact price_ok (u := ()) (by simpa [open_] using w)
  svm_query_ok [exit] at h
  obtain ⟨amounts, waited, inTime, _, p, paid, least, keep, kept, cushion, rfl⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at amounts least
  obtain ⟨nz, paid⟩ := mulDiv_ok paid
  have pos := pos_of_ne nz
  have covered : p.toNat ≤ a.cash.toNat := by
    rw [paid]
    exact Nat.div_le_of_le_mul (Nat.mul_comm a.live.toNat _ ▸ Nat.mul_le_mul_left _ amounts.2)
  have kept := (mulDiv_ok kept).2
  have cushion := UInt64.le_iff_toNat_le.mp cushion
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr covered)] at cushion
  change _ = _ * 2 / 1 at kept
  exact ⟨amounts.1.1.1, amounts.1.1.2, amounts.1.2, amounts.2, UInt64.le_iff_toNat_le.mp waited, inTime, price, least.2,
    paid, covered, by omega⟩

/-- **A leaver never takes money from those who stay**: cash for each share does not fall. -/
theorem exit_is_fair {a : ExitSeen} {slot pay : UInt64} (p : ExitPaid a slot pay) :
    a.cash.toNat * (a.live.toNat - a.shares.toNat) ≤ (a.cash.toNat - pay.toNat) * a.live.toNat := by
  have h : pay.toNat * a.live.toNat ≤ a.cash.toNat * a.shares.toNat := p.exact_ ▸ Nat.div_mul_le_self _ _
  rw [Nat.mul_sub, Nat.sub_mul]
  omega

/-! ### `Settle` -/

structure SettleFair (a : SettleSeen) (slot : UInt64) (b : SettlePlan) : Prop where
  waited : a.ready.toNat ≤ slot.toNat
  inTime : slot - a.ready ≤ WINDOW
  price : FairPrice a.prices slot
  underCap : a.value.toNat + a.amount.toNat ≤ CAP.toNat
  some_ : 0 < b.shares.toNat
  least : a.atLeast.toNat ≤ b.shares.toNat
  exact_ : b.shares.toNat = a.amount.toNat * a.live.toNat / a.value.toNat
  total : b.live.toNat = a.live.toNat + b.shares.toNat

theorem settle_math {signer : PdaSigner (Fin Settle.count)} {now slot : UInt64} {a : SettleSeen} {b : SettlePlan}
    (h : ((settle signer now).compute a slot).eval = .ok b) : SettleFair a slot b := by
  svm_query_ok [settle] at h
  obtain ⟨waited, inTime, price, t, total, cap, s, shares, least, l, live, rfl⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at least
  exact ⟨UInt64.le_iff_toNat_le.mp waited, inTime, price_ok (u := ()) price, add_ok total ▸ UInt64.le_iff_toNat_le.mp cap,
    least.1, least.2, (mulDiv_ok shares).2, add_ok live⟩

/-- **A newcomer never takes money from those who are in**: value for each share does not fall. -/
theorem settle_is_fair {a : SettleSeen} {slot : UInt64} {b : SettlePlan} (p : SettleFair a slot b) :
    a.value.toNat * b.live.toNat ≤ (a.value.toNat + a.amount.toNat) * a.live.toNat := by
  have h : b.shares.toNat * a.value.toNat ≤ a.amount.toNat * a.live.toNat := p.exact_ ▸ Nat.div_mul_le_self _ _
  rw [p.total, Nat.mul_add, Nat.add_mul, Nat.mul_comm a.value.toNat b.shares.toNat]
  omega

/-- **Going in and straight out never makes money**: with no gain in between, the shares of a deposit are paid at most the
deposit. -/
theorem in_and_out_never_profits {a : SettleSeen} {b : SettlePlan} {e : ExitSeen} {s₁ s₂ pay : UInt64}
    (into : SettleFair a s₁ b) (out : ExitPaid e s₂ pay) (own : e.shares.toNat ≤ b.shares.toNat)
    (alone : e.live = b.live) (noGain : e.cash.toNat ≤ a.value.toNat + a.amount.toNat) :
    pay.toNat ≤ a.amount.toNat := by
  have some_ : 0 < e.live.toNat := by
    have := out.some_
    have := out.live
    omega
  have h : b.shares.toNat * a.value.toNat ≤ a.amount.toNat * a.live.toNat := into.exact_ ▸ Nat.div_mul_le_self _ _
  rw [out.exact_]
  refine Nat.div_le_of_le_mul ?_
  rw [alone, into.total]
  calc e.cash.toNat * e.shares.toNat ≤ (a.value.toNat + a.amount.toNat) * b.shares.toNat := Nat.mul_le_mul noGain own
    _ = b.shares.toNat * a.value.toNat + a.amount.toNat * b.shares.toNat := by rw [Nat.add_mul, Nat.mul_comm a.value.toNat]
    _ ≤ a.amount.toNat * a.live.toNat + a.amount.toNat * b.shares.toNat := Nat.add_le_add_right h _
    _ = (a.live.toNat + b.shares.toNat) * a.amount.toNat := by rw [Nat.add_mul, Nat.mul_comm a.live.toNat, Nat.mul_comm b.shares.toNat]

/-! ### `Refund` and `TakeBack` -/

theorem refund_math {signer : PdaSigner (Fin Refund.count)} {now slot : UInt64} {a : RefundSeen} {u : Unit}
    (h : ((refund signer now).compute a slot).eval = .ok u) :
    0 < a.amount.toNat ∧ a.amount.toNat ≤ a.shares.toNat ∧ a.amount.toNat ≤ a.live.toNat := by
  svm_query_ok [refund] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A waiting deposit comes back only after its window, so it can never be both settled and taken back. -/
theorem takeBack_math {signer : PdaSigner (Fin TakeBack.count)} {now slot : UInt64} {a : TakeBackSeen} {u : Unit}
    (h : ((takeBack signer now).compute a slot).eval = .ok u) : a.ready.toNat + WINDOW.toNat < slot.toNat := by
  svm_query_ok [takeBack] at h
  obtain ⟨last, sum, late⟩ := h
  rw [← add_ok sum]
  exact UInt64.lt_iff_toNat_lt.mp late

theorem never_both {a : SettleSeen} {b : TakeBackSeen} {slot : UInt64} {plan : SettlePlan} (same : a.ready = b.ready)
    (settled : SettleFair a slot plan) : ¬ b.ready.toNat + WINDOW.toNat < slot.toNat := by
  have h := UInt64.le_iff_toNat_le.mp settled.inTime
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr settled.waited), same] at h
  omega

/-- The wait of an exit is the full wait. -/
theorem requestExit_math {now slot : UInt64} {a ready : UInt64}
    (h : ((requestExit now).compute a slot).eval = .ok ready) : ready.toNat = slot.toNat + WAIT.toNat := by
  svm_query_ok [requestExit] at h
  exact add_ok h
end Pawlcolator.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Pawlcolator.Proofs."
