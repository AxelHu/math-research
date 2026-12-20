import TwoIndicators.Paths
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Monotonicity of the two normalized endpoints in Lemma 2.
We use a secant slope of the power function at the reciprocal
coordinate. This avoids differentiating the endpoint formulas. -/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d x y R S T U : ℝ}

def secant (q x : ℝ) : ℝ := (1-x^q)/((1-x)*x^(q-1))

def lower (p c d R S : ℝ) : ℝ := (d*(1-S)/(c*R))^(p-1)

def upper (p c d R S : ℝ) : ℝ := (d*S/(c*(1-R)))^(p-1)

theorem secant_inv (q : ℝ) (hx : 0 < x) :
    secant q x = ((x⁻¹)^q-1)/(x⁻¹-1) := by
  rw [secant, Real.rpow_sub_one hx.ne', Real.inv_rpow hx.le]
  have he : 0 < x^q := Real.rpow_pos_of_pos hx _
  have a : (x^q)⁻¹-1 = (1-x^q)/x^q := by field_simp
  have b : x⁻¹-1 = (1-x)/x := by field_simp
  rw [a,b]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem secant_pos (hq : 1 < q) (hx : 0 < x) (hx' : x < 1) :
    0 < secant q x := by
  have h₁ := Real.rpow_lt_self_of_lt_one hx hx' hq
  exact div_pos (sub_pos.mpr (h₁.trans hx')) (mul_pos (sub_pos.mpr hx')
    (Real.rpow_pos_of_pos hx _))

theorem secant_anti (hq : 1 < q) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    secant q y < secant q x := by
  have hy₀ := hx.trans hxy
  have hy₁ := (one_lt_inv₀ hy₀).2 hy
  have hi := (inv_lt_inv₀ hy₀ hx).2 hxy
  have hh := (strictConvexOn_rpow hq).slope_strict_mono_adjacent
    (show (1:ℝ) ∈ Ici 0 by simp)
    (show x⁻¹ ∈ Ici 0 from (inv_pos.mpr hx).le) hy₁ hi
  rw [Real.one_rpow,div_lt_div_iff₀ (sub_pos.mpr hy₁) (sub_pos.mpr hi)] at hh
  rw [secant_inv q hy₀,secant_inv q hx,div_lt_div_iff₀
    (sub_pos.mpr hy₁) (sub_pos.mpr (hy₁.trans hi))]
  linarith only [hh]

theorem endpoints (hpq : p.HolderConjugate q) (w : Arc p c d) (h : Arc q R S) :
    0 < lower p c d R S ∧ lower p c d R S < upper p c d R S := by
  have hx₁ := mul_pos w.1 h.1
  have hx₂ := mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt))
  have hy₁ := mul_pos w.1 (sub_pos.mpr (h.left_lt hpq.symm.lt))
  have hr : d * (1-S) / (c*R) < d * S / (c*(1-R)) := by
    rw [div_lt_div_iff₀ hx₁ hy₁]
    have hall := mul_pos (mul_pos w.1 w.2.1) (sub_pos.mpr (h.sum_gt hpq.symm.lt))
    linarith only [hall]
  exact ⟨Real.rpow_pos_of_pos (div_pos hx₂ hx₁) _,
    Real.rpow_lt_rpow (div_pos hx₂ hx₁).le hr hpq.sub_one_pos⟩

theorem lower_scaled (hpq : p.HolderConjugate q) (w : Arc p c d) (h : Arc q R S) :
    (lower p c d R S / (R/S))^(q-1) = (d/c) / secant q S := by
  have hR := h.1
  have hS := h.2.1
  have hc := w.1
  have hp := div_pos (mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt)))
    (mul_pos hc hR)
  have h₁ := (endpoints hpq w h).1
  have he : (p-1)*(q-1) = 1 := by linarith [hpq.mul_eq_add]
  rw [Real.div_rpow h₁.le (div_pos hR hS).le, lower, ← Real.rpow_mul hp.le, he,
    Real.rpow_one, Real.div_rpow hR.le hS.le, secant,
    show 1-S^q = R^q by linarith [h.2.2], Real.rpow_sub_one hR.ne']
  have hR' := Real.rpow_pos_of_pos hR q
  field_simp

theorem upper_scaled (hpq : p.HolderConjugate q) (w : Arc p c d) (h : Arc q R S) :
    (upper p c d R S / (R/S))^(q-1) = (d/c) * secant q R := by
  have hR := h.1
  have hS := h.2.1
  have hc := w.1
  have hR₁ := sub_pos.mpr (h.left_lt hpq.symm.lt)
  have hp := div_pos (mul_pos w.2.1 hS) (mul_pos hc hR₁)
  obtain ⟨hlo,hhi⟩ := endpoints hpq w h
  have he : (p-1)*(q-1) = 1 := by linarith [hpq.mul_eq_add]
  rw [Real.div_rpow (hlo.trans hhi).le (div_pos hR hS).le, upper,
    ← Real.rpow_mul hp.le, he, Real.rpow_one, Real.div_rpow hR.le hS.le, secant,
    show 1-R^q = S^q by linarith [h.2.2], Real.rpow_sub_one hS.ne']
  have hS' := Real.rpow_pos_of_pos hS q
  have hR' := Real.rpow_pos_of_pos hR (q-1)
  field_simp

theorem shifted_endpoints (hpq : p.HolderConjugate q) (w : Arc p c d)
    (h : Arc q R S) (h' : Arc q T U) (hz : R/S < T/U) :
    lower p c d T U / (T/U) < lower p c d R S / (R/S) ∧
    upper p c d T U / (T/U) < upper p c d R S / (R/S) := by
  have h₀ := hpq.symm.lt
  have hu := div_pos h.1 h.2.1
  have hv := div_pos h'.1 h'.2.1
  have hdc := div_pos w.2.1 w.1
  have ⟨hs,hr⟩ := h.swap.ordered h'.swap hpq.symm.pos hz
  obtain ⟨hlo,hhi⟩ := endpoints hpq w h
  obtain ⟨hlo',hhi'⟩ := endpoints hpq w h'
  constructor
  · apply (Real.rpow_lt_rpow_iff (div_pos hlo' hv).le (div_pos hlo hu).le
      hpq.symm.sub_one_pos).mp
    rw [lower_scaled hpq w h', lower_scaled hpq w h]
    exact div_lt_div_of_pos_left hdc (secant_pos h₀ h.2.1 (h.swap.left_lt h₀))
      (secant_anti h₀ h'.2.1 hs (h.swap.left_lt h₀))
  · apply (Real.rpow_lt_rpow_iff (div_pos (hlo'.trans hhi') hv).le
      (div_pos (hlo.trans hhi) hu).le hpq.symm.sub_one_pos).mp
    rw [upper_scaled hpq w h', upper_scaled hpq w h]
    exact mul_lt_mul_of_pos_left (secant_anti h₀ h.1 hr (h'.left_lt h₀)) hdc

end TwoIndicators
