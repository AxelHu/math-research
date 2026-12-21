import SemigroupLimits.FiniteSupport
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# A finite spectral test for the restriction energy

We use probability Haar measure on the circle of period one.
The law against which the test is evaluated is an arbitrary Borel probability.
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits

variable {μ : Measure Point} [IsProbabilityMeasure μ]
    {f g : Wave} {n m : ℕ} {U : ℝ}

def characterMean (μ : Measure Point) (k : ℤ) : ℂ :=
  ∫ x, fourier k x ∂μ

def SpectrumBound (μ : Measure Point) (m : ℕ) (U : ℝ) : Prop :=
  ∀ s : Finset ℤ, s.card ≤ m → (∑ k ∈ s, ‖characterMean μ k‖^2) ≤ U

def Short (f : Wave) (m : ℕ) : Prop :=
  ∃ s : Finset ℤ, s.card ≤ m ∧ Modes (s : Set ℤ) f

theorem Short.mul (hf : Short f m) (hg : Short g n) : Short (f*g) (m*n) := by
  obtain ⟨s, hc, hs⟩ := hf
  obtain ⟨t, hd, ht⟩ := hg
  refine ⟨(s ×ˢ t).image (fun q => q.1+q.2), card_image_le.trans ?_, hs.mul ht ?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul hc hd
  · intro i hi j hj
    exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨hi,hj⟩, rfl⟩

theorem Short.pow (hf : Short f m) (n : ℕ) : Short (f^n) (m^n) := by
  induction n with
  | zero => exact ⟨{0}, by simp, by rw [pow_zero]; exact Modes.one (by simp)⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

theorem poly_test {I : Type*} [Fintype I] (k : I → ℤ) (a : I → ℂ) :
    ∫ x, poly k a x ∂μ = ∑ i, a i * characterMean μ (k i) := by
  simp only [poly, ContinuousMap.sum_apply, term, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finset_sum]
  · refine sum_congr rfl fun i _ => ?_
    exact integral_const_mul (a i) (fourier (k i) : Wave)
  · intro i _
    exact (continuous_const.mul (fourier (k i) : Wave).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem spectral_test (hf : Short f m) (h : SpectrumBound μ m U) :
    ‖∫ x, f x ∂μ‖^2 ≤ energy f * U := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, he⟩ := hf.as_poly
  have hc : t.card ≤ m := (card_le_card (fun i hi => ht i hi)).trans hs
  have hu := h t hc
  rw [sum_subtype t (fun _ => Iff.rfl)] at hu
  rw [he, poly_energy Subtype.val_injective, poly_test]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left hu (sum_nonneg fun i _ => sq_nonneg _)

theorem real_test {X : Point → ℝ} (hn : Even n) (hX : Continuous X)
    (hf : ∀ x, f x = (X x : ℂ)) (hs : Short f m) (h : SpectrumBound μ (m^n) U) :
    ((∫ x, X x ∂μ)^2)^n ≤ (∫ x, X x^(2*n) ∂haar) * U := by
  have hi := hX.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hp := (hX.pow n).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hj : (∫ x, X x ∂μ)^n ≤ ∫ x, X x^n ∂μ :=
    hn.convexOn_pow.map_integral_le (continuous_id.pow n).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hi hp
  have he := spectral_test (hs.pow n) h
  simp only [energy, ContinuousMap.pow_apply, hf, ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  rw [pow_right_comm]
  refine (pow_le_pow_left₀ (hn.pow_nonneg _) hj 2).trans ?_
  simp_rw [← pow_mul, Nat.mul_comm n 2] at he
  exact he

end
end RestrictionMoments
