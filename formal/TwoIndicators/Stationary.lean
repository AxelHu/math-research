import TwoIndicators.Ends
import TwoIndicators.Scale

/-! The strict monotonicity in equation (15), specialized to the
exposing vectors of the two priority orders. -/

noncomputable section
namespace TwoIndicators

variable {p q c d x y R S T U a b : ℝ}

def ratio (p q c d R S : ℝ) : ℝ :=
  arcChord q (lower p c d R S) (upper p c d R S) / (R/S)^(q-1)

theorem ratio_decreases (hpq : p.HolderConjugate q) (w : Arc p c d)
    (h : Arc q R S) (h' : Arc q T U) (hz : R/S < T/U) :
    ratio p q c d T U < ratio p q c d R S := by
  have hu := div_pos h.1 h.2.1
  have hv := div_pos h'.1 h'.2.1
  obtain ⟨ha,hab⟩ := endpoints hpq w h'
  obtain ⟨_,hAB⟩ := endpoints hpq w h
  obtain ⟨hl,hr⟩ := shifted_endpoints hpq w h h' hz
  have hh := chord_scale_shift hpq.symm.lt (div_pos ha hv)
    (div_lt_div_of_pos_right hab hv) (div_lt_div_of_pos_right hAB hu) hl hr hu hz
  simpa only [ratio,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hv.ne'] using hh

theorem Arc.radius_eq (h : Arc q x y) (hq : 0 < q) :
    radius q 1 (y/x) = x := by
  have hx := h.1
  have hy := h.2.1
  have hxq := Real.rpow_pos_of_pos hx q
  have he : 1 + y^q / x^q = (x^q)⁻¹ := by
    rw [← one_div (x^q)]
    field_simp
    linarith [h.2.2]
  rw [radius,base,one_mul,Real.div_rpow hy.le hx.le,he,
    Real.rpow_neg (by positivity),Real.inv_rpow hxq.le,
    Real.rpow_rpow_inv hx.le hq.ne',inv_inv]

theorem radius_arc (hq : 0 < q) (ha : 0 < a) :
    Arc q (radius q 1 a) (a * radius q 1 a) := by
  have h := radius_pos q zero_lt_one ha
  refine ⟨h,mul_pos ha h,?_⟩
  have he : radius q 1 a ^ q = (1+a^q)⁻¹ := by
    rw [radius,base,one_mul,Real.rpow_neg (by positivity),
      Real.inv_rpow (by positivity), Real.rpow_inv_rpow (by positivity) hq.ne']
  rw [Real.mul_rpow ha.le h.le,he,← one_add_mul, mul_inv_cancel₀ (by positivity)]

theorem chord_den_pos (hq : 1 < q) (ha : 0 < a) (hab : a < b) :
    0 < b * radius q 1 b - a * radius q 1 a :=
  (circle hq zero_lt_one).y_inc ha hab

theorem chord_pos (hq : 1 < q) (ha : 0 < a) (hab : a < b) : 0 < arcChord q a b := by
  have hh := (circle hq zero_lt_one).interior_slope ha hab
  obtain ⟨t,ht,he⟩ := hh
  have hp : 0 < (circle hq zero_lt_one).chord a b := he.symm ▸ Real.rpow_pos_of_pos (ha.trans ht.1) (q-1)
  simpa only [Curve.chord,circle,div_one,neg_sub_neg,arcChord] using hp

theorem arcChord_shift (hq : 1 < q) (ha : 0 < a) (hab : a < b)
    (hxy : x < y) (hax : a < x) (hby : b < y) :
    arcChord q a b < arcChord q x y := by
  have hh := (circle hq zero_lt_one).shift hq ha hab hxy hax hby
  simpa only [Curve.chord,circle,div_one,neg_sub_neg,arcChord] using hh

theorem arcChord_inverse (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) :
    arcChord q b⁻¹ a⁻¹ = (arcChord q a b)⁻¹ := by
  have hq₀ : 0 < q := by linarith
  have aux (x : ℝ) (hx : 0 < x) : radius q 1 x⁻¹ = x * radius q 1 x := by
    have h := (radius_arc hq₀ hx).swap.radius_eq hq₀
    have hpos := radius_pos q zero_lt_one hx
    rwa [show radius q 1 x / (x * radius q 1 x) = x⁻¹ by field_simp] at h
  rw [arcChord,arcChord,aux a ha,aux b hb,inv_mul_cancel_left₀ ha.ne',
    inv_mul_cancel_left₀ hb.ne',inv_div]

theorem chord_below_one (hq : 1 < q) (ha : 0 < a) (hab : a < b) (hprod : a*b < 1) :
    arcChord q a b < 1 := by
  have hb := ha.trans hab
  have h₁ : a < b⁻¹ := by rw [← one_div, lt_div_iff₀ hb]; exact hprod
  have h₂ : b < a⁻¹ := by rw [← one_div, lt_div_iff₀ ha, mul_comm]; exact hprod
  have h := arcChord_shift hq ha hab ((inv_lt_inv₀ hb ha).2 hab) h₁ h₂
  rw [arcChord_inverse hq ha hb] at h
  by_contra! h'
  exact h.not_ge ((inv_le_one_of_one_le₀ h').trans h')

theorem chord_eq_one (hq : 1 < q) (ha : 0 < a) (hab : a < b) (hprod : a*b = 1) :
    arcChord q a b = 1 := by
  have hb := ha.trans hab
  have he : a = b⁻¹ := by rw [← one_div, eq_div_iff hb.ne']; exact hprod
  have hf : b = a⁻¹ := by rw [← one_div, eq_div_iff ha.ne',mul_comm]; exact hprod
  have h := arcChord_inverse hq ha hb
  rw [← he,← hf] at h
  have hp := chord_pos hq ha hab
  rw [← one_div,eq_div_iff hp.ne'] at h
  nlinarith

end TwoIndicators
