import MultiplicativeConvolutions.CoordinateBallEnergy
import MultiplicativeConvolutions.CylinderPowerAlgebra
import MultiplicativeConvolutions.RetainedCylinderL1
/-! The actual coordinate small-ball bound and actual annular Fourier exception deliver a uniform L¹ saving for one retained affine piece. The cylinder-volume cancellation is performed before averaging. -/
noncomputable section
namespace MultiplicativeConvolutions.RetainedOriginalBand
open Set MeasureTheory Metric Filter
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.TrueBandKernel MultiplicativeConvolutions.CylinderPowerAlgebra
open MultiplicativeConvolutions.RetainedCylinderL1 MultiplicativeConvolutions.MeasureLawFourier
open MultiplicativeConvolutions.ScaledSchwartzBands MultiplicativeConvolutions.ScaledBandTaylor
open MultiplicativeConvolutions.DyadicSchwartzCutoff MultiplicativeConvolutions.MeasureBandConvolution
open scoped ENNReal FourierTransform SchwartzMap
variable {J : Type*} [Fintype J] [Nonempty J]
local notation "V" => EuclideanSpace ℝ J
theorem one_retained_band (B : ℝ) : ∃ K : ℝ,0≤K ∧ ∀ (μ : Measure (J→ℝ)) [IsFiniteMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {N τ ε δ : ℝ}, 0<N → 0<τ → μ univ≤1 →
    let R:=N*τ
    let outLaw:=affineLaw (convolveLaw (μ.map eucl) ν) c τ
    (∀ y,μ {z | coordinateHit (Real.log R) y z}≤ENNReal.ofReal (R^(-((Fintype.card J:ℝ)-ε)))) →
    (∀ ξ : V,R≤‖ξ‖→‖ξ‖≤4*R→‖NormSquareFourier.charFun ν ξ‖≤R^(-δ)) →
    (∀ᵐ y ∂outLaw,y∈closedBall c (τ*B)) →
    (∫ x,‖smoothLaw outLaw (scaledBand N (baseBand V)) x‖)≤K*R^(-δ+ε/2)+R⁻¹*(∫ y,‖y‖*‖baseBand V y‖) := by
  obtain ⟨C,hC,hE⟩:=energy_power (J:=J) 4
  let vol:=volume.real (closedBall (0:V) (B+1))
  let W:=fourierBound V
  have hv : 0≤vol:=ENNReal.toReal_nonneg
  refine ⟨(vol*W^2*C)^(1/2:ℝ),Real.rpow_nonneg (by positivity) _,?_⟩
  intro μ _ ν _ c N τ ε δ hN hτ hμ R outLaw hrect hnoise hsup
  have hR : 0<R:=mul_pos hN hτ
  have hcf := smoothed_retained_cylinder_l1 (μ.map eucl) ν (scaledBand_integrable hN (baseBand V))
    (scaledBand_continuous _) (fourier_integrable hN) (scaledBand_bounded hN _) (fourier_bound hN)
    (scaled_annulus hN) (fun ξ hl hu=>hnoise ξ (by simpa only [R,mul_comm τ N] using hl) (by dsimp [R];convert hu using 1;ring))
    hτ c hsup
  have hm : outLaw univ≤1 := by
    dsimp only [outLaw,affineLaw,convolveLaw]
    rw [Measure.map_apply (f:=fun x : V=>c+τ•x) (by fun_prop) MeasurableSet.univ,preimage_univ,
      Measure.map_apply (f:=fun p : V×V=>p.1+p.2) (by fun_prop) MeasurableSet.univ,preimage_univ,
      ←univ_prod_univ,Measure.prod_prod,measure_univ (μ:=ν),mul_one,Measure.map_apply continuous_eucl.measurable MeasurableSet.univ,preimage_univ]
    exact hμ
  have he := hE μ hμ hR hrect
  have he' : τ*(4*N)=4*R:=by dsimp [R];ring
  have hvol : volume (closedBall c (B+1))=ENNReal.ofReal vol := by
    rw [show volume (closedBall c (B+1))=volume (closedBall (0:V) (B+1)) by rw [InnerProductSpace.volume_closedBall,InnerProductSpace.volume_closedBall]]
    exact (ENNReal.ofReal_toReal (measure_closedBall_lt_top (x:=(0:V)) (r:=B+1)).ne).symm

  have hmain := ENNReal.rpow_le_rpow (mul_le_mul_right he (volume (closedBall c (B+1))*ENNReal.ofReal (W^2*(R^(-δ))^2))) (by norm_num : (0:ℝ)≤1/2)
  rw [hvol,cancel_energy hR hv hC] at hmain
  have htail:=true_tail («V»:=V) hN hτ 1
  simp only [pow_one] at htail
  rw [←hvol,←he'] at hmain
  have H:=hcf.trans (add_le_add hmain ((mul_le_mul_left hm _).trans ((one_mul _).le.trans htail)))
  have ht₀ : 0≤(N*τ)⁻¹*(∫ y : V,‖y‖*‖baseBand V y‖) := mul_nonneg (inv_nonneg.mpr hR.le) (integral_nonneg (fun y=>mul_nonneg (norm_nonneg y) (norm_nonneg _)))
  rw [←ENNReal.ofReal_add (by positivity) ht₀] at H
  simp only [ofReal_norm] at H
  rw [←ofReal_integral_norm_eq_lintegral_enorm (smoothLaw_integrable outLaw (scaledBand_integrable hN _) (scaledBand_continuous _))] at H
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) ht₀)).mp H
end MultiplicativeConvolutions.RetainedOriginalBand
