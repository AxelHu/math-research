import PeakFlat.FourierCollision
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Compare the actual Lebesgue Fourier moment over a Euclidean ball
with the small-ball probability for the difference of two actual
independent convolution powers. The compact-frequency bump avoids
shell summation and the comparison constant is independent of the
convolution order. -/
noncomputable section
namespace PeakFlat.ActualMoment
open MeasureTheory Measure Set Metric Real
open LowPassSchwartz LowPassProbability ActualFourierLaw ConvolutionEntropy FourierCollision
open scoped RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem lower_volume_measure_domination
    (κ : Measure V) [IsProbabilityMeasure κ] {c R : ℝ} (hc : 0≤c)
    (hlow : ∀ S⊆closedBall (0:V) R,MeasurableSet S → c*volume.real S≤κ.real S) :
    ENNReal.ofReal c • (volume.restrict (closedBall (0:V) R))≤κ := by
  classical
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  let U := S ∩ closedBall (0:V) R
  have hVol : volume U<∞ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_closedBall (0:V) R).measure_lt_top
  have e := hlow U inter_subset_right (hS.inter measurableSet_closedBall)
  have H := ENNReal.ofReal_le_ofReal e
  rw [ENNReal.ofReal_mul hc,measureReal_def,ENNReal.ofReal_toReal hVol.ne,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top κ U)] at H
  exact H.trans (measure_mono inter_subset_left)

theorem unit_ball_rescaling (f : V→ℝ) {T : ℝ} (hT : 0<T) :
    (∫ x in closedBall (0:V) 1,f (T • x)) =
      (T^Module.finrank ℝ V)⁻¹ * ∫ x in closedBall (0:V) T,f x := by
  let F := (closedBall (0:V) T).indicator f
  have e (x : V) : F (T • x)=
      (closedBall (0:V) 1).indicator (fun y=>f (T • y)) x := by
    have H : T • x∈closedBall (0:V) T↔x∈closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hT.le]
      constructor
      · intro h
        exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) hT
      · intro h
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h hT.le
    by_cases hx : x∈closedBall (0:V) 1
    · exact (Set.indicator_of_mem (H.mpr hx) _).trans (Set.indicator_of_mem hx (fun y : V=>f (T • y))).symm
    · exact (Set.indicator_of_notMem (show T • x∉closedBall (0:V) T from fun h=>hx (H.mp h)) _).trans
        (Set.indicator_of_notMem hx (fun y : V=>f (T • y))).symm
  rw [← integral_indicator measurableSet_closedBall]
  simp_rw [← e]
  rw [Measure.integral_comp_smul_of_nonneg volume F T (hR:=hT.le),smul_eq_mul]
  simp only [F,integral_indicator measurableSet_closedBall]

theorem fourier_even_moment_collision_bound :
    ∃ C>0,∀ (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) {T : ℝ},0<T →
      (∫ ξ in closedBall (0:V) T,‖fourier ν ξ‖^(2*m))≤
        C*T^Module.finrank ℝ V*
          (differenceLaw (convolutionPower ν m)).real (closedBall (0:V) T⁻¹) := by
  obtain ⟨κ,hκ,hBand,c,hc,hLow⟩ := exists_lowPass_probability (V:=V) 1 zero_le_one
  letI := hκ
  have hDom := lower_volume_measure_domination κ hc.le hLow
  refine ⟨c⁻¹,inv_pos.mpr hc,?_ ⟩
  intro ν hν m T hT
  let F (ξ : V) := ‖fourier ν ξ‖^(2*m)
  have hI : Integrable (fun x=>F (T • x)) κ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (((fourier_continuous ν).comp (continuous_const.smul continuous_id)).norm.pow _).aestronglyMeasurable
    · exact ae_of_all _ (fun x=>by
        change ‖‖fourier ν (T • x)‖^(2*m)‖≤1
        rw [norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_one₀ (norm_nonneg _) (fourier_norm_le_one _ _))
  have hb := integral_mono_measure hDom (ae_of_all _ (fun x=>show 0≤F (T • x) from
    pow_nonneg (norm_nonneg _) _)) hI
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul,unit_ball_rescaling F hT] at hb
  have e := hb.trans (lowPass_even_moment_le κ ν hBand m hT)
  change (∫ ξ in closedBall (0:V) T,F ξ)≤_
  have hPow : 0<T^Module.finrank ℝ V := pow_pos hT _
  have P := mul_le_mul_of_nonneg_left e
    (show 0≤c⁻¹*T^Module.finrank ℝ V from (mul_pos (inv_pos.mpr hc) hPow).le)
  convert P using 1
  field_simp

theorem fourier_even_moment_exponent_from_collision
    (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) (A η : ℝ)
    (hA : 0≤A) (hSmall : ∀ r : ℝ,0<r → r≤1 →
      (differenceLaw (convolutionPower ν m)).real (closedBall (0:V) r)≤
        A*r^((Module.finrank ℝ V:ℝ)-η)) :
    ∃ B≥0,∀ T≥1,(∫ ξ in closedBall (0:V) T,‖fourier ν ξ‖^(2*m))≤B*T^η := by
  obtain ⟨C,hC,h⟩ := fourier_even_moment_collision_bound (V:=V)
  refine ⟨C*A,mul_nonneg hC.le hA,fun T hT=>?_⟩
  have ht : 0<T := zero_lt_one.trans_le hT
  have hc := hSmall T⁻¹ (inv_pos.mpr ht) (inv_le_one_of_one_le₀ hT)
  refine (h ν m ht).trans (((mul_le_mul_of_nonneg_left hc
    (mul_nonneg hC.le (pow_nonneg ht.le _)))).trans_eq ?_)
  rw [Real.inv_rpow ht.le,← Real.rpow_natCast,← Real.rpow_neg ht.le]
  calc
    _ = C*A*(T^(Module.finrank ℝ V:ℝ)*T^(-(↑(Module.finrank ℝ V)-η))) := by ring
    _ = _ := by rw [← Real.rpow_add ht,show (Module.finrank ℝ V:ℝ)+(-((Module.finrank ℝ V:ℝ)-η))=η by ring]

def actualSpectrum (ν : Measure V) (δ T : ℝ) : Set V :=
  closedBall 0 T ∩ {ξ | T^(-δ)<‖fourier ν ξ‖}

theorem fourier_large_spectrum_from_collision
    (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) (A η δ : ℝ)
    (hA : 0≤A) (hSmall : ∀ r : ℝ,0<r → r≤1 →
      (differenceLaw (convolutionPower ν m)).real (closedBall (0:V) r)≤
        A*r^((Module.finrank ℝ V:ℝ)-η)) :
    ∃ B≥0,∀ T≥1,volume.real (actualSpectrum ν δ T)≤B*T^(η+(2*(m:ℝ))*δ) := by
  obtain ⟨B,hB,h⟩ := fourier_even_moment_exponent_from_collision ν m A η hA hSmall
  refine ⟨B,hB,fun T hT=>?_⟩
  let S := actualSpectrum ν δ T
  let c := (T^(-δ))^(2*m)
  let f (x : V) := ‖fourier ν x‖^(2*m)
  have ht : 0<T := zero_lt_one.trans_le hT
  have hc : 0<c := pow_pos (Real.rpow_pos_of_pos ht _) _
  have hS : MeasurableSet S := measurableSet_closedBall.inter
    (measurableSet_lt measurable_const (fourier_continuous ν).norm.measurable)
  have hFin : IsFiniteMeasure (volume.restrict (closedBall (0:V) T)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0:V) T).measure_lt_top⟩
  haveI := hFin
  have hF : IntegrableOn f (closedBall (0:V) T) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((fourier_continuous ν).norm.pow _).aestronglyMeasurable
    · exact ae_of_all _ (fun x=>by
        change ‖‖fourier ν x‖^(2*m)‖≤1
        rw [norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_one₀ (norm_nonneg _) (fourier_norm_le_one _ _))
  have hSub : S⊆closedBall (0:V) T := inter_subset_left
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ (Measure.restrict_mono hSub le_rfl)
  have hPoint (x : V) (hx : x∈S) : c≤f x :=
    pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hx.2.le _
  have e : c*volume.real S≤B*T^η := calc
    _ = ∫ x in S,c := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ x in S,f x :=
      setIntegral_mono_on (integrable_const _) (hF.mono_set hSub) hS hPoint
    _ ≤ ∫ x in closedBall (0:V) T,f x :=
      setIntegral_mono_set hF (ae_of_all _ (fun _=>pow_nonneg (norm_nonneg _) _)) (ae_of_all _ hSub)
    _ ≤ _ := h T hT
  change volume.real S≤B*T^(η+(2*(m:ℝ))*δ)
  have eMul : volume.real S*c≤B*T^η := by rw [mul_comm]; exact e
  have e₁ := (le_div_iff₀ hc).mpr eMul
  refine e₁.trans_eq ?_
  change B*T^η/(T^(-δ))^(2*m)=_
  rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,
    show -δ*(↑(2*m):ℝ)=-(2*(m:ℝ)*δ) by push_cast; ring,
    Real.rpow_neg ht.le,div_inv_eq_mul,mul_assoc,← Real.rpow_add ht]

#print axioms fourier_large_spectrum_from_collision
#print axioms fourier_even_moment_collision_bound
#print axioms fourier_even_moment_exponent_from_collision
end PeakFlat.ActualMoment
