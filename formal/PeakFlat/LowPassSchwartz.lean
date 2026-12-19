import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Construct the positive, compact-frequency majorant from an
even real Schwartz bump with small spatial support. -/
noncomputable section
namespace PeakFlat.LowPassSchwartz
open Real Complex MeasureTheory Measure Metric Set SchwartzMap ContinuousLinearMap FourierTransform
open scoped FourierTransform RealInnerProductSpace ComplexConjugate Convolution SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def phase (v x : V) : ℂ := Complex.exp ((↑(2*π*inner ℝ x v):ℂ)*Complex.I)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_norm (v x : V) : ‖phase v x‖=1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_zero (x : V) : phase 0 x=1 := by simp [phase]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_add (v w x : V) : phase (v+w) x=phase v x*phase w x := by
  rw [phase,phase,phase,inner_add_right,←Complex.exp_add]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_neg (v x : V) : phase (-v) x=conj (phase v x) := by
  rw [phase,phase,←Complex.exp_conj]
  simp only [inner_neg_right,mul_neg,Complex.ofReal_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring_nf

omit [FiniteDimensional ℝ V] in
theorem phase_measurable (v : V) : Measurable (phase v) := by
  unfold phase
  fun_prop

def convolutionSquare (f : 𝓢(V,ℂ)) : 𝓢(V,ℂ) := SchwartzMap.convolution (mul ℂ ℂ) f f

theorem convolutionSquare_zero_of_support (f : 𝓢(V,ℂ)) {δ : ℝ}
    (hs : ∀ x,δ≤‖x‖ → f x=0) {v : V} (hv : 2*δ≤‖v‖) :
    convolutionSquare f v=0 := by
  unfold convolutionSquare
  rw [SchwartzMap.convolution_apply]
  change (∫ u : V,f u*f (v-u))=0
  have H (u : V) : f u*f (v-u)=0 := by
    by_cases h : δ≤‖u‖
    · rw [hs u h,zero_mul]
    · rw [hs (v-u) ?_,mul_zero]
      have H := norm_add_le u (v-u)
      rw [show u+(v-u)=v by abel] at H
      linarith only [H,lt_of_not_ge h,hv]
  simp only [H,integral_zero]

theorem conjugate_fourier_of_real_even (f : 𝓢(V,ℂ))
    (hf : ∀ x,conj (f x)=f x) (he : ∀ x,f (-x)=f x) (v : V) :
    conj (𝓕 f v)=𝓕 f v := by
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  let g (x : V) := Complex.exp ((↑(-2*π*inner ℝ x v):ℂ)*Complex.I) • f x
  change conj (∫ x,g x)=∫ x,g x
  refine ((Complex.conjLIE.toLinearIsometry.integral_comp_comm (μ:=volume) g).symm).trans ?_
  have H (x : V) :
      conj (Complex.exp ((↑(-2*π*inner ℝ x v):ℂ)*Complex.I) • f x)=
        Complex.exp ((↑(-2*π*inner ℝ (-x) v):ℂ)*Complex.I) • f (-x) := by
    simp [smul_eq_mul,hf,he,←Complex.exp_conj,inner_neg_left,mul_neg,neg_mul]
    exact Or.inl (by rw [Complex.conj_ofNat])
  change (∫ x,conj (g x))=∫ x,g x
  dsimp only [g]
  simp only [H]
  exact ((LinearIsometryEquiv.neg ℝ (E:=V)).measurePreserving.integral_comp
    (LinearIsometryEquiv.neg ℝ (E:=V)).toHomeomorph.measurableEmbedding
    (fun x=>Complex.exp ((↑(-2*π*inner ℝ x v):ℂ)*Complex.I) • f x))

def densityCore (f : 𝓢(V,ℂ)) (x : V) : ℝ := ‖𝓕 f x‖^2

theorem fourier_convolutionSquare_eq_density (f : 𝓢(V,ℂ))
    (hf : ∀ x,conj (f x)=f x) (he : ∀ x,f (-x)=f x) (v : V) :
    𝓕 (convolutionSquare f) v=(densityCore f v:ℂ) := by
  unfold convolutionSquare densityCore
  rw [SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,mul_apply']
  nth_rw 2 [←conjugate_fourier_of_real_even f hf he v]
  rw [Complex.mul_conj,Complex.sq_norm]

theorem integral_density_character_eq_convolution (f : 𝓢(V,ℂ))
    (hf : ∀ x,conj (f x)=f x) (he : ∀ x,f (-x)=f x) (v : V) :
    (∫ x, phase v x*(densityCore f x:ℂ))=convolutionSquare f v := by
  have E : 𝓕⁻ (𝓕 (convolutionSquare f) : 𝓢(V,ℂ))=convolutionSquare f :=
    FourierTransform.fourierInv_fourier_eq _
  have H : (𝓕⁻ (𝓕 (convolutionSquare f)) : 𝓢(V,ℂ)) v=convolutionSquare f v :=
    congrArg (fun g : 𝓢(V,ℂ)=>g v) E
  simp only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',smul_eq_mul] at H
  simpa only [fourier_convolutionSquare_eq_density f hf he] using H

theorem density_character_vanishes (f : 𝓢(V,ℂ))
    (hf : ∀ x,conj (f x)=f x) (he : ∀ x,f (-x)=f x) {δ : ℝ}
    (hs : ∀ x,δ≤‖x‖ → f x=0) (hδ : 2*δ≤1) {v : V} (hv : 1≤‖v‖) :
    (∫ x,phase v x*(densityCore f x:ℂ))=0 :=
  (integral_density_character_eq_convolution f hf he v).trans
    (convolutionSquare_zero_of_support f hs (hδ.trans hv))

#print axioms phase_add
#print axioms convolutionSquare_zero_of_support
#print axioms integral_density_character_eq_convolution
#print axioms density_character_vanishes
end PeakFlat.LowPassSchwartz
