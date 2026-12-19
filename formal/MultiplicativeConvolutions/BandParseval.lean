import MultiplicativeConvolutions.MeasureBandConvolution
import Mathlib.Analysis.Fourier.Inversion

/-! Parseval for continuous integrable bands with integrable classical
Fourier transform. The actual classical transform appears on both
sides of the equality. -/
noncomputable section
namespace MultiplicativeConvolutions.BandParseval
open Set Filter MeasureTheory Complex
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.MeasureBandConvolution
open scoped RealInnerProductSpace FourierTransform ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem inverse_as_phase (g : V→ℂ) (x : V) :
    𝓕⁻ g x=∫ ξ,phase ⟪ξ,x⟫*g ξ := by
  rw [Real.fourierInv_eq']
  rfl

theorem transform_parseval {f : V→ℂ} (hfc : Continuous f) (hfi : Integrable f)
    (hF : Integrable (𝓕 f)) :
    (∫ x,‖f x‖^2) = ∫ ξ,‖𝓕 f ξ‖^2 := by
  have Hx (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm]
  have hinv (x : V) : conj (f x)=(∫ ξ,negPhase ξ x*conj (𝓕 f ξ)) := by
    have H := congrFun (hfc.fourierInv_fourier_eq hfi hF) x
    rw [inverse_as_phase] at H
    calc
      _ = conj (∫ ξ,phase ⟪ξ,x⟫*𝓕 f ξ) := congrArg (starRingEnd ℂ) H.symm
      _ = ∫ ξ,conj (phase ⟪ξ,x⟫*𝓕 f ξ) := (integral_conj (μ:=volume)
        (f:=fun ξ=>phase ⟪ξ,x⟫*𝓕 f ξ)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        rw [map_mul,←phase_neg,negPhase,real_inner_comm x ξ]
  have hphase : Continuous (fun p : V×V=>negPhase p.2 p.1) :=
    continuous_phase.comp ((continuous_fst.inner continuous_snd).neg)
  have Hg : Integrable (fun x=>conj (𝓕 f x)) :=
    (RCLike.conjLIE (K:=ℂ)).integrable_comp_iff.mpr hF
  have Hint : Integrable (Function.uncurry (fun x ξ=>negPhase ξ x*(f x*conj (𝓕 f ξ))))
      (volume.prod volume) :=
    (hfi.mul_prod Hg).norm.mono' (hphase.aestronglyMeasurable.mul (hfi.mul_prod Hg).aestronglyMeasurable)
      (Eventually.of_forall (fun p=>by
        change ‖negPhase p.2 p.1*(f p.1*conj (𝓕 f p.2))‖≤‖f p.1*conj (𝓕 f p.2)‖
        rw [norm_mul,negPhase_norm,one_mul]))
  apply Complex.ofReal_inj.mp
  simp_rw [←integral_complex_ofReal,Hx]
  calc
    _ = ∫ x,∫ ξ,negPhase ξ x*(f x*conj (𝓕 f ξ)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hinv]
      calc
        _ = ∫ ξ,f x*(negPhase ξ x*conj (𝓕 f ξ)) := (integral_const_mul _ _).symm
        _ = _ := integral_congr_ae (Eventually.of_forall (fun ξ=>by ring))
    _ = ∫ ξ,∫ x,negPhase ξ x*(f x*conj (𝓕 f ξ)) := integral_integral_swap Hint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      calc
        _ = ∫ x,(negPhase ξ x*f x)*conj (𝓕 f ξ) :=
          integral_congr_ae (Eventually.of_forall (fun x=>by ring))
        _ = (∫ x,negPhase ξ x*f x)*conj (𝓕 f ξ) := integral_mul_const _ _
        _ = _ := by rw [fourier_as_phase f ξ]

end MultiplicativeConvolutions.BandParseval
