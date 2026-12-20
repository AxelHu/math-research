import TwoIndicators.Scale

/-!
Secants for the lower construction. Circle coordinates are those of
TwoIndicators. The comparison is against an unweighted power chord.
-/

noncomputable section
namespace FiniteHeightDeficit
open Set TwoIndicators

variable {q a b t : ℝ}

def powerCurve (hq : 1 < q) : Curve q where
  X x := x ^ q / q
  Y x := x
  w _ := 1
  pos _ _ := one_pos
  dx x hx := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := q) (Or.inl hx.ne')).div_const q
    have hq0 : 0 < q := by linarith
    convert h using 1
    field_simp
  dy x _ := hasDerivAt_id' x

/-- Break in the second-to-first coordinate ratio. -/
def knot (q a b : ℝ) : ℝ := (b ^ q - a ^ q) / (q * (b - a))

def horizontal (q a : ℝ) := radius q 1 a

def vertical (q a : ℝ) := a * horizontal q a

theorem power_chord (hq : 1 < q) (a b : ℝ) :
    (powerCurve hq).chord a b = knot q a b := by
  simp only [Curve.chord, powerCurve, knot]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem vertical_increasing (hq : 1 < q) (ha : 0 < a) (hab : a < b) :
    0 < vertical q b - vertical q a :=
  (circle hq (one_pos : (0:ℝ) < 1)).y_inc ha hab

theorem vertical_step (hq : 1 < q) (ha : 0 < a) (hab : a < b) :
    vertical q b - vertical q a ≤ b - a := by
  let C := circle hq (one_pos : (0:ℝ) < 1)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope C.Y C.w hab
    (fun y hy => (C.dy y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => C.dy y (ha.trans hy.1))
  have hq0 : 0 < q := by linarith
  have hx0 := ha.trans hx.1
  have hbase : 1 ≤ base q 1 x := by
    rw [base, one_mul]
    linarith [Real.rpow_pos_of_pos hx0 q]
  have hw : C.w x ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith [inv_pos.mpr hq0])
  rw [he, div_le_iff₀ (sub_pos.mpr hab), one_mul] at hw
  exact hw

theorem knot_pos (hq : 1 < q) (ha : 0 < a) (hab : a < b) :
    0 < knot q a b :=
  div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab (by linarith : 0 < q)))
    (mul_pos (by linarith) (sub_pos.mpr hab))

theorem knot_step (hq : 1 < q) (ha : 0 < a) (hab : a < b) :
    horizontal q a - horizontal q b < knot q a b * (vertical q b - vertical q a) := by
  let C := circle hq (one_pos : (0:ℝ) < 1)
  have hq0 : 0 < q := by linarith
  have hm : StrictAntiOn (fun x => C.w x / (powerCurve hq).w x) (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    change density q 1 y / 1 < density q 1 x / 1
    simp only [div_one, density]
    apply Real.rpow_lt_rpow_of_neg (base_pos q one_pos hx0)
    · simp only [base, one_mul]
      exact add_lt_add_right (Real.rpow_lt_rpow hx0.le hxy hq0) 1
    · linarith [inv_pos.mpr hq0]
  have h := (powerCurve hq).reweight C hq ha hab hm
  rw [power_chord,Curve.chord,div_lt_iff₀ (C.y_inc ha hab)] at h
  simpa only [C, circle, div_one, neg_sub_neg, horizontal, vertical] using h

theorem knot_cost (hq : 1 < q) (ha : 0 < a) (hab : a < b) :
    knot q a b * (vertical q b - vertical q a) ≤ b^q / q - a^q / q := by
  have h := mul_le_mul_of_nonneg_left (vertical_step hq ha hab) (knot_pos hq ha hab).le
  refine h.trans_eq ?_
  have hq0 : 0 < q := by linarith
  have hab0 : 0 < b - a := sub_pos.mpr hab
  rw [knot]
  field_simp

theorem knot_scale (hq : 1 < q) (ht : 0 < t) (ha : 0 < a) (hab : a < b) :
    knot q (t*a) (t*b) = t^(q-1) * knot q a b := by
  rw [knot, knot, Real.mul_rpow ht.le ha.le, Real.mul_rpow ht.le (ha.trans hab).le,
    Real.rpow_sub_one ht.ne', ← mul_sub, ← mul_sub]
  have hq0 : 0 < q := by linarith
  have hab0 : 0 < b - a := sub_pos.mpr hab
  field_simp

end FiniteHeightDeficit
