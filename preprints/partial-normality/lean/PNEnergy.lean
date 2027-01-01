import PNProbability

/-! # The weighted Weyl integral and the matrix of pair correlations -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory
open scoped ComplexConjugate

def weyl (P : ℕ → ℝ) (u : ℕ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ i ∈ range N, u i * wave (P i*x)

theorem square_identity (P : ℕ → ℝ) (u : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    ((‖weyl P u N x‖^2:ℝ):ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N, (u i * conj (u j)) * wave ((P i - P j)*x) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold weyl
  rw [map_sum,sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sub_mul, sub_eq_add_neg,wave_add,wave_negative,map_mul]
  ring

theorem weyl_energy (P : ℕ → ℝ) (u : ℕ → ℂ) (N : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∫ x, ‖weyl P u N x‖^2 ∂μ) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, ‖fourier μ (P i - P j)‖ := by
  let F := fun i j x => (u i * conj (u j)) * wave ((P i - P j)*x)
  have normle (i j : ℕ) : ‖u i * conj (u j)‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hu _) (norm_nonneg _) (hu _)
  have ok (i j : ℕ) : Integrable (F i j) μ := by
    have cont : Continuous (F i j) :=
      continuous_const.mul (wave_cont.comp (continuous_const.mul continuous_id))
    refine (integrable_const (1:ℝ)).mono' cont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    show ‖(u i * conj (u j)) * wave ((P i - P j)*x)‖ ≤ 1
    rw [norm_mul,wave_unit,mul_one]
    exact normle i j
  have id : ((∫ x, ‖weyl P u N x‖^2 ∂μ : ℝ):ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N, (u i * conj (u j)) * fourier μ (P i - P j) := by
    have move : (∫ x, ((‖weyl P u N x‖^2:ℝ):ℂ) ∂μ) =
        ((∫ x, ‖weyl P u N x‖^2 ∂μ : ℝ):ℂ) := integral_ofReal
    rw [← move]
    simp_rw [square_identity]
    have ok' (i : ℕ) (_ : i ∈ range N) : Integrable (fun x => ∑ j ∈ range N, F i j x) μ :=
      integrable_finset_sum _ (fun j _ => ok i j)
    rw [integral_finset_sum _ ok']
    refine sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum _ (fun j _ => ok i j)]
    exact sum_congr rfl (fun j _ => integral_const_mul (u i * conj (u j)) (fun x => wave ((P i-P j)*x)))
  have nonneg : 0 ≤ ∫ x, ‖weyl P u N x‖^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have eq := congrArg norm id
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonneg] at eq
  refine eq.le.trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (normle _ _)

end Normality
