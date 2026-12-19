import ConditionalPowers.PhysicalBandDensity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped FourierTransform ENNReal
namespace ConditionalPowers.ComplexTransferBand
open LocalizedTail PhysicalBandDensity BandDeletion SchwartzLowPass
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def realPart (φ : SchwartzMap V ℂ) : SchwartzMap V ℝ := SchwartzMap.postcompCLM (Complex.reCLM) φ

def diff (φ : SchwartzMap V ℂ) (a : ℝ) (x : V) := dilated φ (2*a) x-dilated φ a x

theorem unit (φ : SchwartzMap V ℂ) (h : (𝓕 φ) 0=1) : (∫ x, realPart φ x)=1 := by
  have hz : (∫ x,φ x)=1 := by simpa [SchwartzMap.fourier_coe,Real.fourier_eq] using h
  change (∫ x, RCLike.re (φ x))=1
  exact (integral_re (φ.integrable (μ:=volume))).trans (congrArg Complex.re hz)

theorem lower (φ : SchwartzMap V ℂ) (ν : Measure V) [IsFiniteMeasure ν] (a : ℝ) :
    bandNorm (delta (realPart φ) a) ν ≤ bandNorm (diff φ a) ν := by
  have H (x : V) : Integrable (fun y=>diff φ a (x-y)) ν := by
    apply Integrable.of_bound (C:=((|(2*a)^Module.finrank ℝ V|+|a^Module.finrank ℝ V|)*
      SchwartzMap.seminorm ℝ 0 0 φ)) (by unfold diff dilated;fun_prop)
    apply Filter.Eventually.of_forall
    intro y
    refine (norm_sub_le _ _).trans ?_
    simp only [dilated,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (abs_nonneg _))
  have he (z : V) : delta (realPart φ) a z = ((diff φ a z).re:ℂ) := by
    simp only [delta,kernel,diff,dilated,realPart,SchwartzMap.postcompCLM_apply,Complex.reCLM_apply,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.ofReal_sub,Complex.ofReal_mul]
  apply lintegral_mono
  intro x
  change ‖∫ y,delta (realPart φ) a (x-y) ∂ν‖ₑ ≤ ‖∫ y,diff φ a (x-y) ∂ν‖ₑ
  simp_rw [he]
  rw [integral_complex_ofReal,show (∫ y,(diff φ a (x-y)).re ∂ν)=(∫ y,diff φ a (x-y) ∂ν).re from integral_re (H x)]
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

#print axioms lower
end ConditionalPowers.ComplexTransferBand
