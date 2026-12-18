import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Algebra.Order.Chebyshev

/-! The smooth-cutoff Fourier coefficient decay follows from the
integrable derivative norms, with control in an outer L² measure. -/
noncomputable section
namespace ConditionalPowers.CoefficientIBP

open MeasureTheory
open scoped FourierTransform
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z]

def derivativeL1 (g : SchwartzMap V ℂ) (n : ℕ) : ℝ :=
  ∫ x, ‖iteratedFDeriv ℝ n g x‖

def derivativeBudget (g : SchwartzMap V ℂ) (n : ℕ) : ℝ :=
  ∑ i∈Finset.range (n+1), derivativeL1 g i

theorem derivativeL1_nonneg (g : SchwartzMap V ℂ) (i : ℕ) :
    0≤derivativeL1 g i := integral_nonneg fun _ => norm_nonneg _

theorem fourier_pow_bound (g : SchwartzMap V ℂ) (n : ℕ) (w : V) :
    ‖w‖^n * ‖𝓕 (g : V → ℂ) w‖ ≤ (2:ℝ)^n * derivativeBudget g n := by
  have H := Real.pow_mul_norm_iteratedFDeriv_fourier_le (V:=V) (E:=ℂ)
    (f:=(g : V → ℂ)) (K:=0) (N:=⊤) (k:=0) (n:=n) (g.smooth ⊤)
    (fun i j _ _ => g.integrable_pow_mul_iteratedFDeriv volume i j)
    (by simp) le_top w
  simpa [derivativeBudget,derivativeL1,Finset.sum_product,Finset.range_one,norm_iteratedFDeriv_zero] using H

theorem fourier_coefficient_bound (g : SchwartzMap V ℂ) (n : ℕ) (w : V) :
    ‖𝓕 (g : V → ℂ) w‖ ≤ ((4:ℝ)^n/(1+‖w‖)^n)*derivativeBudget g n := by
  have hG : 0≤derivativeBudget g n := Finset.sum_nonneg fun i _ => derivativeL1_nonneg g i
  have hnorm : ‖𝓕 (g : V → ℂ) w‖ ≤ derivativeBudget g n := by
    have h := fourier_pow_bound g 0 w
    simp only [pow_zero,one_mul] at h
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => derivativeL1_nonneg g i))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm ‖𝓕 (g : V → ℂ) w‖]
  by_cases hw : ‖w‖≤1
  · calc
      _ ≤ (2:ℝ)^n*‖𝓕 (g : V → ℂ) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n) (norm_nonneg _)
      _ ≤ (4:ℝ)^n * derivativeBudget g n := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hnorm (norm_nonneg _) (by positivity)
  · calc
      _ ≤ ((2:ℝ)*‖w‖)^n*‖𝓕 (g : V → ℂ) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge hw]) n) (norm_nonneg _)
      _ ≤ (4:ℝ)^n * derivativeBudget g n := by
        rw [mul_pow,mul_assoc,show (4:ℝ)^n=2^n*2^n by rw [← mul_pow]; norm_num]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (fourier_pow_bound g n w) (by positivity)

/-- The coefficient decay after integrating against the actual
outer frequency law; only the finitely many derivative energies
enter. The estimate is valid at the zero mode as well. -/
theorem coefficient_l2 (ν : Measure Z) (G : Z → SchwartzMap V ℂ) (n : ℕ) (w : V)
    (B : ℕ → ℝ)
    (hI : ∀ i≤n, Integrable (fun z => (derivativeL1 (G z) i)^2) ν)
    (hB : ∀ i≤n, (∫ z, (derivativeL1 (G z) i)^2 ∂ν) ≤ B i) :
    (∫ z, ‖𝓕 (G z : V → ℂ) w‖^2 ∂ν) ≤
      (((4:ℝ)^n/(1+‖w‖)^n)^2*(n+1)) * ∑ i∈Finset.range (n+1), B i := by
  let C := ((4:ℝ)^n/(1+‖w‖)^n)
  have hN : 0≤(n+1:ℝ) := by positivity
  let F (z : Z) := ∑ i∈Finset.range (n+1), (derivativeL1 (G z) i)^2
  have hF : Integrable F ν := integrable_finset_sum _ (fun i hi =>
      hI i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hMean : (∫ z,F z ∂ν) ≤ ∑ i∈Finset.range (n+1), B i := by
    unfold F
    rw [integral_finset_sum _ (fun i hi => hI i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
    exact Finset.sum_le_sum fun i hi => hB i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  calc
    _ ≤ ∫ z, (C^2*(n+1))*F z ∂ν := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hF.const_mul (C^2*(n+1)))
      refine Filter.Eventually.of_forall fun z => ?_
      have hs : (derivativeBudget (G z) n)^2≤(n+1)*F z := by
        simpa [derivativeBudget,F] using
          (sq_sum_le_card_mul_sum_sq (s:=Finset.range (n+1)) (f:=derivativeL1 (G z)))
      calc
        _ ≤ (C*derivativeBudget (G z) n)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (fourier_coefficient_bound (G z) n w) 2
        _ ≤ _ := by
          change (C*derivativeBudget (G z) n)^2 ≤ C^2*(n+1)*F z
          rw [mul_pow,mul_assoc]
          exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hMean (mul_nonneg (sq_nonneg _) hN)

end ConditionalPowers.CoefficientIBP
