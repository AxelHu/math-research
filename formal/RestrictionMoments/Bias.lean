import RestrictionMoments.CharacterTest

/-!
# Testing the normalized Fourier coefficients of the sampler
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits
open scoped ComplexConjugate

variable {μ : Measure Point} [IsProbabilityMeasure μ]
    {s : Finset ℤ} {n : ℕ} {U L : ℝ}

def restricted (μ : Measure Point) (s : Finset ℤ) :=
  ∑ k ∈ s, ‖characterMean μ k‖ ^ 2

def testRow (μ : Measure Point) (s : Finset ℤ) : Wave :=
  (Real.sqrt (restricted μ s) : ℂ)⁻¹ •
    poly (fun k : ↥s => k.val) (fun k => conj (characterMean μ k.val))

def testReal (μ : Measure Point) (s : Finset ℤ) (x : Point) :=
  (testRow μ s x).re

theorem testMean (hM : 0 < restricted μ s) :
    ∫ x, testReal μ s x ∂μ = Real.sqrt (restricted μ s) := by
  have hi := (testRow μ s).continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  unfold testReal
  refine (integral_re hi).trans ?_
  change (∫ x, testRow μ s x ∂μ).re = _
  have h : ∫ x, testRow μ s x ∂μ = (Real.sqrt (restricted μ s) : ℂ) := by
    change (∫ x, (Real.sqrt (restricted μ s) : ℂ)⁻¹ *
      poly (fun k : ↥s => k.val) (fun k => conj (characterMean μ k.val)) x ∂μ) = _
    refine (integral_const_mul (μ := μ) (Real.sqrt (restricted μ s) : ℂ)⁻¹
      (poly (fun k : ↥s => k.val) (fun k => conj (characterMean μ k.val)))).trans ?_
    refine (congrArg ((Real.sqrt (restricted μ s) : ℂ)⁻¹ * ·)
      (poly_test (μ := μ) (fun k : ↥s => k.val)
        (fun k => conj (characterMean μ k.val)))).trans ?_
    rw [← div_eq_inv_mul]
    apply (div_eq_iff (by exact_mod_cast (Real.sqrt_pos_of_pos hM).ne' :
      (Real.sqrt (restricted μ s) : ℂ) ≠ 0)).mpr
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt hM.le, restricted,
      Complex.ofReal_sum, sum_subtype s (fun _ => Iff.rfl)]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.ofReal_re]

theorem testShort (μ : Measure Point) (s : Finset ℤ) :
    ∃ f : Wave, Short f (2*s.card) ∧ ∀ x, f x = (testReal μ s x : ℂ) := by
  let g := testRow μ s
  let t := s ∪ s.image (fun k => -k)
  have hm : Modes (s : Set ℤ) g :=
    (poly_modes (k := fun k : ↥s => k.val)
      (fun k => k.property) (fun k => conj (characterMean μ k.val))).smul _
  have hg : Modes (t : Set ℤ) (g + star g) := by
    refine .add (hm.mono (fun k hk => mem_union_left _ hk))
      (hm.conjugate fun k hk => mem_union_right _ ?_)
    exact mem_image_of_mem (fun k => -k) hk
  refine ⟨(2 : ℂ)⁻¹ • (g + star g), ⟨t, ?_, hg.smul _⟩, ?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  · intro x
    change (2 : ℂ)⁻¹ * (g x + conj (g x)) = ((g x).re : ℂ)
    rw [Complex.add_conj]
    push_cast
    ring

theorem restriction_power (hn : Even n) (hM : 0 < restricted μ s)
    (hU : 0 ≤ U) (h : SpectrumBound μ ((2*s.card)^n) U)
    (hL : (∫ x, testReal μ s x ^ (2*n) ∂haar) ≤ L) :
    (restricted μ s)^n ≤ L * U := by
  obtain ⟨f, hf, hx⟩ := testShort μ s
  have he := real_test hn
    (Complex.continuous_re.comp (testRow μ s).continuous) hx hf h
  change ((∫ x, testReal μ s x ∂μ)^2)^n ≤ _ at he
  rw [testMean hM, Real.sq_sqrt hM.le] at he
  exact he.trans (mul_le_mul_of_nonneg_right hL hU)

end
end RestrictionMoments
