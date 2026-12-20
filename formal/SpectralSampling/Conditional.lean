import SpectralSampling.Gap
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real

/-!
# A conditional spectral profile on circle representatives

This interface records the conditional identities used in the paper.
The zero-level test is the conditional-expectation identity restricted
to one invariant event.  The period conclusions are proved below.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

def periodic (x : ℝ) (r : ℕ) : Prop := ∃ a : ℤ, ((2:ℝ)^r-1)*x = a

def chord (r : ℕ) (x : ℝ) : ℝ :=
  ‖unitPhase (((2:ℝ)^r-1)*x) - 1‖^2

theorem chord_zero {x : ℝ} {r : ℕ} (h : chord r x = 0) : periodic x r := by
  unfold chord at h
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, unitPhase, Complex.exp_eq_one_iff] at h
  obtain ⟨a,ha⟩ := h
  refine ⟨a, Complex.ofReal_injective ?_⟩
  have hp : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_right_cancel₀ hp
  push_cast at ha ⊢
  rw [← ha]
  ring

theorem rational_of_periodic {x : ℝ} {r : ℕ} (hr : 0 < r) (h : periodic x r) :
    ∃ a : ℚ, x = a := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(a:ℚ) / ((2:ℚ)^r-1), ?_⟩
  have hp := one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hr.ne'
  push_cast
  exact (eq_div_iff (sub_pos.mpr hp).ne').mpr (by rwa [mul_comm])

structure Profile (μ : Measure ℝ) where
  phase : ℕ → ℝ
  weight : ℝ → ℕ → ℝ
  nonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ weight x i
  total : ∀ᵐ x ∂μ, HasSum (weight x) 1
  projection : ∀ᵐ x ∂μ, boundedCoefficients (weight x) phase
  integrable_tail : ∀ m, Integrable (fun x => tail (weight x) m) μ
  zero_integrable : ∀ r, Integrable (fun x =>
    if defect (weight x) phase r = 0 then chord r x else 0) μ
  zero_test : ∀ r, (∫ x, (if defect (weight x) phase r = 0 then chord r x else 0) ∂μ) =
    ∫ x, (if defect (weight x) phase r = 0 then defect (weight x) phase r else 0) ∂μ

namespace Profile

variable {μ : Measure ℝ} (s : Profile μ)

def error (m : ℕ) : ℝ := ∫ x, tail (s.weight x) m ∂μ

theorem tail_nonneg : ∀ᵐ x ∂μ, ∀ m, 0 ≤ tail (s.weight x) m := by
  filter_upwards [s.nonneg, s.total] with x hx ht
  intro m
  exact sub_nonneg.mpr (mass_prefix hx ht m)

theorem error_nonneg (m : ℕ) : 0 ≤ s.error m :=
  integral_nonneg_of_ae (s.tail_nonneg.mono (fun _ h => h m))

theorem error_antitone : Antitone s.error := by
  intro i j hij
  apply integral_mono_ae (s.integrable_tail j) (s.integrable_tail i)
  filter_upwards [s.nonneg] with x hx
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hij) (fun k _ _ => hx k)) _

theorem zero_periodic : ∀ᵐ x ∂μ, ∀ r, defect (s.weight x) s.phase r = 0 → periodic x r := by
  rw [ae_all_iff]
  intro r
  have ht := s.zero_test r
  have hz (x : ℝ) : (if defect (s.weight x) s.phase r = 0 then
      defect (s.weight x) s.phase r else 0) = 0 := by split <;> first | assumption | rfl
  simp only [hz, integral_zero] at ht
  have he := (integral_eq_zero_iff_of_nonneg (by
    intro x
    change 0 ≤ if _ then chord r x else 0
    split
    · exact sq_nonneg _
    · exact le_rfl) (s.zero_integrable r)).mp ht
  filter_upwards [he] with x hx
  intro hx0
  apply chord_zero
  simpa only [hx0, if_true, Pi.zero_apply] using hx

end Profile
end
end SpectralSampling
