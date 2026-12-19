import MultiplicativeConvolutions.ActualTaylorReadout
import MultiplicativeConvolutions.CompactQuadraticTaylor
import MultiplicativeConvolutions.PhysicalRepresentativeAverage
import MultiplicativeConvolutions.ScaledBandTaylor
/-! Transfer an affine band estimate to the true nonlinear image, on a compact physical region and under an actual coupling. All constants precede the cylinder scale. -/
noncomputable section
namespace MultiplicativeConvolutions.TaylorBandTransfer
open MeasureTheory Set Filter
open MultiplicativeConvolutions.ActualTaylorReadout MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.ScaledBandTaylor MultiplicativeConvolutions.CompactQuadraticTaylor
open MultiplicativeConvolutions.MeasureBandConvolution MultiplicativeConvolutions.MarkovBandNorm
open scoped SchwartzMap
variable {I X : Type*} [Fintype I] {q : ℕ} [MeasurableSpace X]
theorem nonlinear_transfer {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hf : Measurable F)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin q)) ℂ) {D : ℝ} :
    ∃ r M : ℝ,0<r ∧ 0≤M ∧ ∀ (P : Measure X) [IsProbabilityMeasure P] (x y : X→I→ℝ),
    Measurable x → Measurable y → (∀ᵐ z ∂P,x z∈K) → ∀ {N τ : ℝ},0<N → 0≤τ → τ*D≤r →
    (∀ᵐ z ∂P,‖y z-x z‖≤τ*D) →
    bandNorm (P.map (fun z=>eucl (F (y z)))) (ScaledSchwartzBands.scaledBand N ψ) ≤
      bandNorm (P.map (fun z=>approx F (x z) (y z))) (ScaledSchwartzBands.scaledBand N ψ)+M*(N*τ^2) := by
  obtain ⟨r,L,hr,hL,hrem⟩:=compact_remainder hΩ hK hKΩ F hF
  let e:=(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q=>ℝ)).symm.toContinuousLinearMap
  let j:= ∫ u,‖fderiv ℝ ψ u‖
  have hj : 0≤j:=integral_nonneg (fun _=>norm_nonneg _)
  refine ⟨r,‖e‖*L*D^2*j,hr,by positivity,?_⟩
  intro P inst x y hx hy hxK N τ hN hτ hd hclose
  let A:=fun z=>eucl (F (y z))
  let B:=fun z=>approx F (x z) (y z)
  have hA : Measurable A:=continuous_eucl.measurable.comp (hf.comp hy)
  have hB : Measurable B:=(measurable_approx F hf).comp (hx.prodMk hy)
  have hpt : ∀ᵐ z ∂P,‖A z-B z‖≤‖e‖*L*(τ*D)^2:=by
    filter_upwards [hxK,hclose] with z hz hxy
    have H:=hrem (x z) hz (y z) (hxy.trans hd)
    have he : A z-B z=e (F (y z)-F (x z)-fderiv ℝ F (x z) (y z-x z)):=by
      change e (F (y z))-e (F (x z)+fderiv ℝ F (x z) (y z-x z))=_
      rw [←map_sub];apply congrArg e;abel
    rw [he]
    calc
      _ ≤ ‖e‖*‖F (y z)-F (x z)-fderiv ℝ F (x z) (y z-x z)‖:=e.le_opNorm _
      _ ≤ ‖e‖*(L*‖y z-x z‖^2):=mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _ ≤ ‖e‖*(L*(τ*D)^2):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hL) (norm_nonneg _)
      _ = _:=by ring
  have he:=actual_scaled_coupled_smoothing_l1 P hA hB hN ψ hpt
  rw [probReal_univ,one_mul] at he
  let f:=ScaledSchwartzBands.scaledBand N ψ
  let g:=smoothLaw (P.map A) f
  let b:=smoothLaw (P.map B) f
  have gi : Integrable g:=smoothLaw_integrable _ (ScaledSchwartzBands.scaledBand_integrable hN ψ) (scaledBand_continuous ψ)
  have bi : Integrable b:=smoothLaw_integrable _ (ScaledSchwartzBands.scaledBand_integrable hN ψ) (scaledBand_continuous ψ)
  calc
    _ ≤ ∫ z,‖b z‖+‖g z-b z‖:=integral_mono gi.norm (bi.norm.add (gi.sub bi).norm)
      (fun z=>by simpa only [add_comm] using norm_le_norm_sub_add (g z) (b z))
    _ = (∫ z,‖b z‖)+(∫ z,‖g z-b z‖):=integral_add bi.norm (gi.sub bi).norm
    _ ≤ (∫ z,‖b z‖)+(‖e‖*L*(τ*D)^2)*(N*j):=add_le_add_right he _
    _ = _:=by change _= (∫ z,‖b z‖)+_;ring
end MultiplicativeConvolutions.TaylorBandTransfer
