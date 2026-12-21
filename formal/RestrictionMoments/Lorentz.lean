import RestrictionMoments.CharacterTest
import Mathlib.Analysis.MeanInequalities

/-!
# The Lorentz condition in logarithmic bins of squared coefficient size
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory Real SemigroupLimits

def heavy (μ : Measure Point) (s : Finset ℤ) (j : ℕ) :=
  s.filter (fun k => exp (-(j : ℝ)) < ‖characterMean μ k‖ ^ 2)

def profile (μ : Measure Point) (s : Finset ℤ) (j : ℕ) :=
  exp (-(j : ℝ)) * (heavy μ s j).card

/-- For finite Lorentz index `s` take `v = s / 2`. The second clause is weak
square summability. The bound is tested on all finite frequency sets. -/
def Lorentz (μ : Measure Point) (ρ K : ℝ) : Prop :=
  (∃ v : ℝ, 1 < v ∧ ρ = 1 - 1/v ∧
    ∀ (s : Finset ℤ) (m : ℕ), (∑ j ∈ range m, profile μ s j ^ v) ≤ K^v) ∨
  (ρ = 1 ∧ ∀ (s : Finset ℤ) (j : ℕ), profile μ s j ≤ K)

variable {μ : Measure Point} {ρ K : ℝ}

theorem profile_nonneg (μ : Measure Point) (s : Finset ℤ) (j : ℕ) :
    0 ≤ profile μ s j := by unfold profile; positivity

theorem Lorentz.weak (h : Lorentz μ ρ K) (hK : 0 ≤ K) (s : Finset ℤ) (j : ℕ) :
    profile μ s j ≤ K := by
  rcases h with ⟨v,hv,_,hp⟩ | ⟨_,hp⟩
  · apply (rpow_le_rpow_iff (profile_nonneg μ s j) hK (zero_lt_one.trans hv)).mp
    exact (single_le_sum (f := fun i => profile μ s i ^ v)
      (fun i _ => rpow_nonneg (profile_nonneg μ s i) v)
      (mem_range.mpr (Nat.lt_succ_self j))).trans (hp s (j+1))
  · exact hp s j

theorem Lorentz.sum_bound (h : Lorentz μ ρ K) (hK : 0 ≤ K) (s : Finset ℤ) (m : ℕ) :
    (∑ j ∈ range m, profile μ s j) ≤ (m : ℝ)^ρ * K := by
  rcases h with ⟨v,hv,rfl,hp⟩ | ⟨rfl,hp⟩
  · apply (rpow_le_rpow_iff
      (sum_nonneg (fun i _ => profile_nonneg μ s i)) (by positivity) (zero_lt_one.trans hv)).mp
    have hh := Real.rpow_sum_le_const_mul_sum_rpow (range m) (profile μ s) hv.le
    simp_rw [abs_of_nonneg (profile_nonneg μ s _), card_range] at hh
    rw [Real.mul_rpow (by positivity) hK, ← Real.rpow_mul (by positivity),
      sub_mul, one_mul, div_mul_cancel₀ _ (zero_lt_one.trans hv).ne']
    exact hh.trans (mul_le_mul_of_nonneg_left (hp s m) (by positivity))
  · apply (sum_le_sum (s := range m) fun j _ => hp s j).trans
    rw [sum_const, card_range, nsmul_eq_mul, Real.rpow_one]

theorem slices {y : ℝ} (hy : y ≤ 1) (m : ℕ) :
    y ≤ exp (-(m : ℝ)) + exp 1 *
      (∑ j ∈ range (m+1), if exp (-(j : ℝ)) < y then exp (-(j : ℝ)) else 0) := by
  induction m with
  | zero => simpa [not_lt.mpr hy] using hy
  | succ m ih =>
    rw [sum_range_succ, mul_add]
    by_cases he : exp (-(m.succ : ℝ)) < y
    · rw [if_pos he, ← exp_add, Nat.cast_succ, show (1 : ℝ) + -(m+1) = -(m:ℝ) by ring]
      linarith [exp_pos (-((m:ℝ)+1))]
    · rw [if_neg he]
      refine (not_lt.mp he).trans (le_add_of_nonneg_right ?_)
      rw [mul_zero, add_zero]
      refine mul_nonneg (exp_pos _).le (sum_nonneg ?_)
      intro i _
      split <;> positivity

variable [IsProbabilityMeasure μ]

theorem coefficient_layers (s : Finset ℤ) (m : ℕ) :
    (∑ k ∈ s, ‖characterMean μ k‖^2) ≤
      s.card * exp (-(m : ℝ)) + exp 1 * ∑ j ∈ range (m+1), profile μ s j := by
  have hc (k : ℤ) : ‖characterMean μ k‖^2 ≤ 1 := by
    have h₀ := norm_integral_le_of_norm_le_const (μ := μ) (f := (fourier k : Wave))
      (Filter.Eventually.of_forall (fourier k : Wave).norm_coe_le_norm)
    have he : ‖characterMean μ k‖ ≤ 1 := by
      simpa only [characterMean, fourier_norm, probReal_univ, one_mul] using h₀
    exact pow_le_one₀ (norm_nonneg _) he
  refine (sum_le_sum fun k _ => slices (hc k) m).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
  apply le_of_eq
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

end
end RestrictionMoments
