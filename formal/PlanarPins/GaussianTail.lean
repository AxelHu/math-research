import PlanarPins.Deletion
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform Gaussian tails, with an explicit constant depending only on the fixed scale gap. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def tax (e : ℝ) := exp ((1/e)^2)

theorem pay_log {R e : ℝ} (hr : 1 ≤ R) (he : 0 < e) :
    2*log R ≤ (R^e)^2+(1/e)^2 := by
  have hp := zero_lt_one.trans_le hr
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hp e)
  rw [log_rpow hp] at h
  have hl : log R ≤ (1/e)*R^e := by
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ he]
    linarith only [h]
  linarith only [hl,sq_nonneg (R^e-1/e)]

theorem tail {R U e r : ℝ} (hr : 1 ≤ R) (he : 0 < e) (hu : 0 < U)
    (h : U*R^e ≤ |r|) :
    gauss U r ≤ tax e * R^(-2:ℝ) * gauss (2*U) r := by
  have hp := zero_lt_one.trans_le hr
  have hq : R^e ≤ |r/U| := by
    rw [abs_div,abs_of_pos hu,le_div_iff₀ hu,mul_comm]
    exact h
  have hs := pow_le_pow_left₀ (rpow_pos_of_pos hp e).le hq 2
  rw [sq_abs] at hs
  have he' : (r/(2*U))^2 = (r/U)^2/4 := by field_simp;ring
  unfold gauss tax
  rw [rpow_def_of_pos hp,←exp_add,←exp_add,exp_le_exp,he']
  linarith only [hs,pay_log hr he,mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg (r/U)),
    sq_nonneg (r/U)]

theorem low {U r : ℝ} (hu : 0 < U) (h : |r| ≤ U) :
    1 ≤ exp π * gauss U r := by
  have hh : |r/U| ≤ 1 := by rw [abs_div,abs_of_pos hu,div_le_one hu];exact h
  have h' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,one_pow] at h'
  unfold gauss
  rw [←exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left h' pi_pos.le]

theorem three_parts {R U V e A B r z : ℝ} (hr : 1 ≤ R) (he : 0 < e)
    (hu : 0 < U) (hv : 0 < V) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z)
    (h : z ≤ A) (mid : V ≤ |r| → |r| ≤ U*R^e → z ≤ B) :
    z*gauss U r ≤
      B*gauss U r+(A*tax e*R^(-2:ℝ))*gauss (2*U) r+exp π*(z*gauss V r) := by
  have hg := (gauss_pos U r).le
  have h₁ : 0 ≤ B*gauss U r := mul_nonneg hb hg
  have h₂ : 0 ≤ (A*tax e*R^(-2:ℝ))*gauss (2*U) r := by
    have hp := zero_lt_one.trans_le hr
    have hh := gauss_pos (2*U) r
    unfold tax
    positivity
  have h₃ := mul_nonneg (exp_pos π).le (mul_nonneg hz (gauss_pos V r).le)
  rcases le_total |r| V with h'|h'
  · apply le_add_of_nonneg_of_le (add_nonneg h₁ h₂)
    linarith only [mul_le_mul_of_nonneg_left ((gauss_le_one U r).trans (low hv h')) hz]
  rcases le_total |r| (U*R^e) with h''|h''
  · exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (mid h' h'') hg) h₂) h₃
  · apply le_add_of_le_of_nonneg _ h₃
    apply le_add_of_nonneg_of_le h₁
    exact (mul_le_mul_of_nonneg_right h hg).trans (by
      linarith only [mul_le_mul_of_nonneg_left (tail hr he hu h'') ha])

end Trace

end PlanarPins
