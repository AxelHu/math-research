import PeakFlat.EntropyBarrier
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Choosing phases that capture the actual complex mean of a
rounded word law, including the zero-modulus edge case. -/
noncomputable section
namespace PeakFlat.EntropyPhase
open Real Finset MeasureTheory EntropyBarrier

theorem align_complex_mean (z : ℂ) :
    ∃ w : ℂ,‖w‖=1 ∧ w*z=(‖z‖:ℂ) := by
  by_cases hz : z=0
  · refine ⟨1,by norm_num,?_⟩
    subst z
    simp only [mul_zero,norm_zero,Complex.ofReal_zero]
  · let w : ℂ := (‖z‖:ℂ)/z
    refine ⟨w,?_ ,?_⟩
    · rw [show w=(‖z‖:ℂ)/z from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)]
    · exact div_mul_cancel₀ _ hz

variable {I J : Type*}

theorem rounded_phase_tests (B : Finset I) (L : Finset J) (p : I→ℝ)
    (χ : J→I→ℂ) (hχ : ∀ j∈L,∀ i∈B,‖χ j i‖≤1) {γ : ℝ}
    (hPeak : ∀ j∈L,γ/2≤‖∑ i∈B,(p i:ℂ)*χ j i‖) :
    ∃ w : J→ℂ,(∀ j,‖w j‖=1) ∧
      (∀ j∈L,∀ i∈B,|(w j*χ j i).re|≤1) ∧
      ∀ j∈L,γ/2≤∑ i∈B,p i*(w j*χ j i).re := by
  classical
  choose w hw hW using fun j=>align_complex_mean (∑ i∈B,(p i:ℂ)*χ j i)
  refine ⟨w,hw,fun j hj i hi=>?_ ,fun j hj=>?_⟩
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,hw,one_mul]
    exact hχ j hj i hi
  · have E : ∑ i∈B,p i*(w j*χ j i).re=‖∑ i∈B,(p i:ℂ)*χ j i‖ := by
      calc
        _ = ((∑ i∈B,(p i:ℂ)*(w j*χ j i)):ℂ).re := by
          rw [Complex.re_sum]
          simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        _ = (w j*(∑ i∈B,(p i:ℂ)*χ j i)).re := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun i _=>by ring)
        _ = _ := by rw [hW,Complex.ofReal_re]
    rw [E]
    exact hPeak j hj

theorem finite_entropy_fourier_lower (B : Finset I) (L : Finset J) (p : I→ℝ)
    (χ : J→I→ℂ) (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1)
    (hχ : ∀ j∈L,∀ i∈B,‖χ j i‖≤1) {γ : ℝ} (hγ : 0≤γ) (hγ' : γ≤1)
    (hPeak : ∀ j∈L,γ/2≤‖∑ i∈B,(p i:ℂ)*χ j i‖) :
    ∃ w : J→ℂ,(∀ j,‖w j‖=1) ∧
      ∀ M : ℝ, (∑ i∈B,∏ j∈L,(1+γ/4*(w j*χ j i).re))≤M →
        entropy B p≤log M-(L.card:ℝ)*γ^2/16 := by
  obtain ⟨w,hw,hA,hB⟩ := rounded_phase_tests B L p χ hχ hPeak
  exact ⟨w,hw,fun _ hM=>finite_peak_entropy_bound B L p (fun j i=>(w j*χ j i).re)
    hp hm hA hγ hγ' hB hM⟩

variable {X : Type*} [MeasurableSpace X]

/-- The measurable rounding error in a Fourier or other unit
complex observable costs at most the pointwise error; thus a true
peak of height gamma survives rounding at height gamma/2. -/
theorem rounded_complex_peak (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X→ℂ) (hf : Integrable f μ) (hg : Integrable g μ) {γ : ℝ}
    (hA : γ≤‖∫ x,f x ∂μ‖) (hB : ∀ᵐ x ∂μ,‖f x-g x‖≤γ/2) :
    γ/2≤‖∫ x,g x ∂μ‖ := by
  have H := norm_integral_le_of_norm_le_const hB
  rw [integral_sub hf hg,probReal_univ,mul_one] at H
  have H' : ‖∫ x,f x ∂μ‖ ≤
      ‖(∫ x,f x ∂μ)-(∫ x,g x ∂μ)‖+‖∫ x,g x ∂μ‖ := by
    have E := norm_add_le ((∫ x,f x ∂μ)-(∫ x,g x ∂μ)) (∫ x,g x ∂μ)
    simpa only [sub_add_cancel] using E
  linarith only [H,H',hA]

#print axioms align_complex_mean
#print axioms rounded_phase_tests
#print axioms finite_entropy_fourier_lower
#print axioms rounded_complex_peak
end PeakFlat.EntropyPhase
