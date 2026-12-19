import MultiplicativeConvolutions.AnnularSmoothedEnergy
import MultiplicativeConvolutions.LocalizedSmoothLawL1
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! L1 bound for a retained affine cylinder. After Cauchy--Schwarz
the small cylinder's volume cancels the inverse dilation Jacobian.
The only other term is the exact kernel tail. -/
noncomputable section
namespace MultiplicativeConvolutions.RetainedCylinderL1
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.SmoothLawEnergy
open MultiplicativeConvolutions.MeasureLawFourier
open MultiplicativeConvolutions.AnnularSmoothedEnergy
open MultiplicativeConvolutions.LocalizedSmoothLawL1
open scoped RealInnerProductSpace FourierTransform ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem smoothed_retained_cylinder_l1 (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : V→ℂ} (hfi : Integrable f) (hfc : Continuous f) (hfF : Integrable (𝓕 f))
    {K : ℝ} (hK : ∀ x,‖f x‖≤K) {W D L U τ : ℝ}
    (hW : ∀ ξ,‖𝓕 f ξ‖≤W)
    (hF : ∀ ξ,𝓕 f ξ≠0→L≤‖ξ‖ ∧ ‖ξ‖≤U)
    (hN : ∀ ξ,τ*L≤‖ξ‖→‖ξ‖≤τ*U→‖NormSquareFourier.charFun ν ξ‖≤D)
    (hτ : 0<τ) (c : V) {B : ℝ}
    (hS : ∀ᵐ y ∂affineLaw (convolveLaw μ ν) c τ,y∈closedBall c (τ*B)) :
    let lambdaLaw := affineLaw (convolveLaw μ ν) c τ
    (∫⁻ x,ENNReal.ofReal ‖smoothLaw lambdaLaw f x‖) ≤
      (volume (closedBall c (B+1))*ENNReal.ofReal (W^2*D^2)*
        (∫⁻ ξ in closedBall (0:V) (τ*U),ENNReal.ofReal (‖NormSquareFourier.charFun μ ξ‖^2)))^(1/2:ℝ)+
      lambdaLaw univ*(∫⁻ z in (ball (0:V) τ)ᶜ,ENNReal.ofReal ‖f z‖) := by
  let lambdaLaw := affineLaw (convolveLaw μ ν) c τ
  let A := closedBall c (τ*B+τ)
  let g (x : V) := ENNReal.ofReal ‖smoothLaw lambdaLaw f x‖
  let vol := volume (closedBall c (B+1))
  let E := ∫⁻ ξ in closedBall (0:V) (τ*U),ENNReal.ofReal (‖NormSquareFourier.charFun μ ξ‖^2)
  let Q := ENNReal.ofReal (W^2*D^2)
  let Z := ENNReal.ofReal (τ^Module.finrank ℝ V)⁻¹
  change (∫⁻ x,g x)≤(vol*Q*E)^(1/2:ℝ)+lambdaLaw univ*(∫⁻ z in (ball (0:V) τ)ᶜ,ENNReal.ofReal ‖f z‖)
  have hg : Measurable g := ENNReal.continuous_ofReal.measurable.comp
    (smoothLaw_continuous lambdaLaw hfc hK).norm.measurable
  have hA : MeasurableSet A := isClosed_closedBall.measurableSet
  have H2 : (∫⁻ x,g x^2)≤Q*Z*E := by
    dsimp only [g,lambdaLaw,Q,Z,E]
    simp only [←ENNReal.ofReal_pow (norm_nonneg _)]
    exact smoothed_annular_l2 μ ν hfi hfc hfF hK hW hF hN hτ c
  have h2A : (∫⁻ x in A,g x^2)≤Q*Z*E :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans H2
  let J := (ENNReal.ofReal τ)^(Module.finrank ℝ V)
  have hvol : volume A=J*vol := by
    change volume (closedBall c (τ*B+τ))=J*volume (closedBall c (B+1))
    have Hr : τ*B+τ=τ*(B+1) := by ring
    rw [Hr,InnerProductSpace.volume_closedBall,InnerProductSpace.volume_closedBall,
      ENNReal.ofReal_mul hτ.le,mul_pow]
    dsimp only [J]
    ac_rfl
  have hZ : Z*J=1 := by
    have hp : 0<(τ^Module.finrank ℝ V) := pow_pos hτ _
    change ENNReal.ofReal (τ^Module.finrank ℝ V)⁻¹*(ENNReal.ofReal τ)^(Module.finrank ℝ V)=1
    rw [←ENNReal.ofReal_pow hτ.le,←ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',
      ENNReal.ofReal_one]
  have hIn : (∫⁻ x in A,g x)≤(vol*Q*E)^(1/2:ℝ) := calc
    _ ≤ (∫⁻ x in A,g x^2)^(1/2:ℝ)*volume A^(1/2:ℝ) := local_l1_small_volume volume A hg
    _ ≤ (Q*Z*E)^(1/2:ℝ)*(J*vol)^(1/2:ℝ) := by
      rw [hvol]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (z:=1/2) h2A (by norm_num)) _
    _ = _ := by
      have He : (Q*Z*E)*(J*vol)=vol*Q*E := by
        calc
          _ = (Z*J)*(vol*Q*E) := by ac_rfl
          _ = _ := by rw [hZ,one_mul]
      exact (ENNReal.mul_rpow_of_nonneg (Q*Z*E) (J*vol) (z:=1/2) (by norm_num)).symm.trans
        (congrArg (fun x : ℝ≥0∞=>x^(1/2:ℝ)) He)
  rw [←lintegral_add_compl g hA]
  exact add_le_add hIn (smoothLaw_ball_tail lambdaLaw hfc hK c (τ*B) τ hS)

end MultiplicativeConvolutions.RetainedCylinderL1
