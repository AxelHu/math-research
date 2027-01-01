import PNProbability

/-! # Finite Riesz products with real frequencies -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory
open scoped ComplexConjugate

namespace Deviation

structure Series where
  w : ℕ → ℝ
  pos : 0 < w 0
  twice : ∀ i, 2 * w i ≤ w (i+1)
  u : ℕ → ℂ
  bound : ∀ i, ‖u i‖ ≤ 1

namespace Series

variable (S : Series)

def row (i : ℕ) (x : ℝ) : ℝ := (S.u i * wave (S.w i*x)).re

def density (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range n, (1 + t * S.row i x)

def twisted (t : ℝ) (n : ℕ) (h : ℝ) (x : ℝ) : ℂ :=
  (S.density t n x : ℂ) * wave (h*x)

def coeff (μ : Measure ℝ) (t : ℝ) (n : ℕ) (h : ℝ) : ℂ :=
  ∫ x, S.twisted t n h x ∂μ

theorem row_le (i : ℕ) (x : ℝ) : |S.row i x| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, wave_unit, mul_one]
  exact S.bound i

theorem row_cont (i : ℕ) : Continuous (S.row i) :=
  Complex.continuous_re.comp
    (continuous_const.mul (wave_cont.comp (continuous_const.mul continuous_id)))

theorem density_cont (t : ℝ) (n : ℕ) : Continuous (S.density t n) :=
  continuous_finset_prod _ (fun i _ =>
    continuous_const.add (continuous_const.mul (S.row_cont i)))

theorem bounded (t : ℝ) (n : ℕ) (x : ℝ) :
    ‖S.density t n x‖ ≤ (1+|t|)^n := by
  rw [density,Real.norm_eq_abs,abs_prod]
  have h (i : ℕ) : |1+t*S.row i x| ≤ 1+|t| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (S.row_le i x))
  refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h i)).trans ?_
  rw [prod_const,card_range]

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem density_int (t : ℝ) (n : ℕ) : Integrable (S.density t n) μ :=
  (integrable_const ((1+|t|)^n)).mono' (S.density_cont t n).aestronglyMeasurable
    (Filter.Eventually.of_forall (S.bounded t n))

theorem twisted_int (t : ℝ) (n : ℕ) (h : ℝ) : Integrable (S.twisted t n h) μ := by
  have c : Continuous (S.twisted t n h) :=
    (Complex.continuous_ofReal.comp (S.density_cont t n)).mul
      (wave_cont.comp (continuous_const.mul continuous_id))
  refine (integrable_const ((1+|t|)^n)).mono' c.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => ?_))
  rw [twisted, norm_mul, wave_unit, mul_one, Complex.norm_real]
  exact S.bounded t n x

theorem split_row (t : ℝ) (n : ℕ) (h x : ℝ) :
    S.twisted t (n+1) h x =
      S.twisted t n h x +
      ((t:ℂ)/2 * S.u n) * S.twisted t n (h+S.w n) x +
      ((t:ℂ)/2 * conj (S.u n)) * S.twisted t n (h-S.w n) x := by
  have step : S.density t (n+1) x = S.density t n x * (1+t*S.row n x) :=
    prod_range_succ _ _
  have id : ((S.row n x : ℝ) : ℂ) =
      (S.u n * wave (S.w n*x) + conj (S.u n) * conj (wave (S.w n*x))) / 2 := by
    rw [← map_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,row]
    ring
  simp only [twisted, step, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    id,add_mul,neg_mul,sub_eq_add_neg,wave_add,wave_negative]
  ring

theorem recurrence (t : ℝ) (n : ℕ) (h : ℝ) :
    S.coeff μ t (n+1) h =
      S.coeff μ t n h +
      ((t:ℂ)/2 * S.u n) * S.coeff μ t n (h+S.w n) +
      ((t:ℂ)/2 * conj (S.u n)) * S.coeff μ t n (h-S.w n) := by
  have hi := S.twisted_int μ t n
  have hp := (hi (h+S.w n)).const_mul ((t:ℂ)/2 * S.u n)
  have hm := (hi (h-S.w n)).const_mul ((t:ℂ)/2 * conj (S.u n))
  unfold coeff
  simp_rw [S.split_row t n h]
  have h0 : Integrable (fun x => S.twisted t n h x +
      ((t:ℂ)/2 * S.u n) * S.twisted t n (h+S.w n) x) μ := (hi h).add hp
  rw [integral_add h0 hm, integral_add (hi h) hp]
  exact congrArg₂ (· + ·)
    (congrArg (_ + ·) (integral_const_mul ((t:ℂ)/2 * S.u n)
      (S.twisted t n (h+S.w n)) (μ := μ)))
    (integral_const_mul ((t:ℂ)/2 * conj (S.u n)) (S.twisted t n (h-S.w n)) (μ := μ))

omit [IsFiniteMeasure μ] in
theorem unweighted (t : ℝ) (n : ℕ) :
    S.coeff μ t n 0 = ((∫ x, S.density t n x ∂μ : ℝ) : ℂ) := by
  unfold coeff twisted
  have h0 : wave 0 = 1 := by simpa using wave_int 0
  simp only [zero_mul, h0, mul_one]
  exact integral_ofReal

end Series
end Deviation

end Normality
