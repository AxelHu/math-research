import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Power inequalities for the cost budget. Only the comparison between
L d^(q-1) and L^(q-1) d needs q at least two.
-/

noncomputable section
namespace RareLevels

variable {p q x y A C d L : ℝ}

theorem split_power (hx : 0 ≤ x) (hq : 0 < q) :
    x^q = x * x^(q-1) := by
  have h : 1 + (q-1) = q := by ring
  conv_lhs => rw [← h]
  exact Real.rpow_one_add' hx (by rw [h]; exact hq.ne')

theorem cost_drop (hq : 1 < q) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (x-y) * x^(q-1) ≤ x^q - y^q := by
  have hx := hy.trans hyx
  have hm := Real.rpow_le_rpow hy hyx (sub_nonneg.mpr hq.le)
  rw [split_power hx (zero_lt_one.trans hq),split_power hy (zero_lt_one.trans hq)]
  linarith only [mul_le_mul_of_nonneg_left hm hy]

theorem swap_power (hq : 2 ≤ q) (hL : 0 ≤ L) (hd : L ≤ d) :
    L^(q-1)*d ≤ L*d^(q-1) := by
  have h₁ : 0 < q-1 := by linarith
  rw [split_power hL h₁,split_power (hL.trans hd) h₁]
  have hh := Real.rpow_le_rpow hL hd (show 0 ≤ q-1-1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hL (hL.trans hd))]

theorem remove_cap (hq : 2 ≤ q) (hL : 0 ≤ L) (hd : L ≤ d) :
    L^(q-1)*d ≤ d^q-(d-L)^q := by
  have hv := cost_drop (q := q) (by linarith) (sub_nonneg.mpr hd)
    (sub_le_self d hL)
  rw [sub_sub_cancel] at hv
  exact (swap_power hq hL hd).trans hv

def cap (p q A s : ℝ) := A*(q*s)^(p-1)

theorem cap_power (hpq : p.HolderConjugate q) (ha : 0 ≤ A) {s : ℝ} (hs : 0 ≤ s) :
    (cap p q A s)^(q-1) = q * A^(q-1) * s := by
  have hv := mul_nonneg hpq.symm.pos.le hs
  have h : (p-1)*(q-1)=1 := by linarith [hpq.mul_eq_add]
  rw [cap,Real.mul_rpow ha (Real.rpow_nonneg hv _),← Real.rpow_mul hv,
    h,Real.rpow_one]
  ring

theorem tangent_drop (hq : 1 < q) (hC : 0 ≤ C) (hA : C ≤ A) :
    A^q - (A-C)^q ≤ q*A^(q-1)*C := by
  rcases (hC.trans hA).eq_or_lt with ha|ha
  · have hc := le_antisymm (hA.trans ha.ge) hC
    rw [hc,sub_zero,sub_self,mul_zero]
  have hv : -1 ≤ -C/A := (le_div_iff₀ ha).mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left
    (one_add_mul_self_le_rpow_one_add hv hq.le) (Real.rpow_nonneg ha.le q)
  rw [← Real.mul_rpow ha.le (by linarith : 0 ≤ 1 + -C/A),
    show A*(1 + -C/A) = A-C by field_simp; ring] at hh
  rw [Real.rpow_sub_one ha.ne']
  field_simp at hh ⊢
  linarith only [hh]

end RareLevels
