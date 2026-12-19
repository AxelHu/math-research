import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-! Average a conditional fixed-calendar jump estimate without losing
the probability of the exceptional tail-law event. -/
noncomputable section
namespace MultiplicativeConvolutions.AverageConditionalJumpProbability
open MeasureTheory Filter Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω]

theorem conditional_jump_average_bound (Q : Measure Ω) [IsProbabilityMeasure Q]
    (j F : Ω→ℝ) (hj : Integrable j Q) (hF : Integrable F Q) (hJ : ∀ᵐ x ∂Q,0≤j x ∧ j x≤1)
    (hPos : ∀ᵐ x ∂Q,0≤F x) (U : Set Ω) (hU : MeasurableSet U)
    (a η L : ℝ) (ha : 0<a) (hExc : Q.real U≤η)
    (hGood : ∀ᵐ x ∂Q,x∉U→a*j x≤F x) (hMean : (∫ x,F x ∂Q)≤L) :
    (∫ x,j x ∂Q)≤η+L/a := by
  let g := Uᶜ.indicator j
  let b := U.indicator j
  have hg : Integrable g Q := hj.indicator hU.compl
  have hb : Integrable b Q := hj.indicator hU
  have hSum : (fun x=>g x+b x)=j := by
    funext x
    unfold g b
    by_cases h : x∈U <;> simp [h]
  have hBdom : ∀ᵐ x ∂Q,b x≤U.indicator (fun _=>1) x := by
    filter_upwards [hJ] with x h
    unfold b
    by_cases hx : x∈U
    · simpa only [indicator_of_mem hx] using h.2
    · simp only [indicator_of_notMem hx,le_refl]
  have hBd := integral_mono_ae hb ((integrable_const 1).indicator hU) hBdom
  rw [integral_indicator_const _ hU,smul_eq_mul,mul_one] at hBd
  have hD : ∀ᵐ x ∂Q,a*g x≤F x := by
    filter_upwards [hGood,hPos] with x h hz
    by_cases hx : x∈U
    · unfold g
      rwa [indicator_of_notMem (by simpa only [mem_compl_iff,not_not] using hx),mul_zero]
    · unfold g
      simpa only [indicator_of_mem (mem_compl hx)] using h hx
  have hD' := (integral_mono_ae (hg.const_mul a) hF hD).trans hMean
  rw [integral_const_mul] at hD'
  have hGd : (∫ x,g x ∂Q)≤L/a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
  rw [←hSum,integral_add hg hb]
  linarith only [hBd,hGd,hExc]

end MultiplicativeConvolutions.AverageConditionalJumpProbability
