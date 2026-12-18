import MultiplicativeConvolutions.MeasureBandConvolution

/-! Multiplication of genuine law Fourier transforms under convolution
and the precise change of frequency under an affine rescaling. -/
noncomputable section
namespace MultiplicativeConvolutions.MeasureLawFourier
open Set Filter MeasureTheory Complex
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.NormSquareFourier
open scoped RealInnerProductSpace FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def convolveLaw (μ ν : Measure V) : Measure V := (μ.prod ν).map fun p=>p.1+p.2
def affineLaw (μ : Measure V) (c : V) (τ : ℝ) : Measure V := μ.map (fun x=>c+τ•x)

instance (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (convolveLaw μ ν) := by unfold convolveLaw; infer_instance

instance (μ : Measure V) [IsFiniteMeasure μ] (c : V) (τ : ℝ) :
    IsFiniteMeasure (affineLaw μ c τ) := by unfold affineLaw; infer_instance

theorem charFun_convolveLaw [SecondCountableTopology V] (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : V) :
    NormSquareFourier.charFun (convolveLaw μ ν) ξ =
      NormSquareFourier.charFun μ ξ*NormSquareFourier.charFun ν ξ := by
  let f (x : V) := phase ⟪ξ,x⟫
  have hf : Continuous f := continuous_phase.comp (continuous_const.inner continuous_id)
  have hM : Measurable (fun p : V×V=>p.1+p.2) := (continuous_fst.add continuous_snd).measurable
  have hi : Integrable (fun p : V×V=>f (p.1+p.2)) (μ.prod ν) :=
    Integrable.of_bound (hf.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable 1
      (Eventually.of_forall (fun _=>(phase_norm _).le))
  change (∫ z,f z ∂(μ.prod ν).map (fun p=>p.1+p.2))=(∫ x,f x ∂μ)*(∫ y,f y ∂ν)
  rw [integral_map hM.aemeasurable hf.aestronglyMeasurable,integral_prod _ hi]
  have HP (x y : V) : f (x+y)=f x*f y := by
    dsimp [f]
    rw [inner_add_right,phase_add]
  calc
    _ = ∫ x,f x*(∫ y,f y ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [HP]
      exact integral_const_mul _ _
    _ = _ := integral_mul_const _ _

theorem charFun_affineLaw (μ : Measure V) (c : V) (τ : ℝ) (ξ : V) :
    NormSquareFourier.charFun (affineLaw μ c τ) ξ =
      phase ⟪ξ,c⟫*NormSquareFourier.charFun μ (τ•ξ) := by
  let f (x : V) := phase ⟪ξ,x⟫
  have hf : Continuous f := continuous_phase.comp (continuous_const.inner continuous_id)
  have hM : Measurable (fun x : V=>c+τ•x) :=
    (continuous_const.add (continuous_const.smul continuous_id)).measurable
  change (∫ z,f z ∂μ.map (fun x=>c+τ•x))=phase ⟪ξ,c⟫*(∫ x,phase ⟪τ•ξ,x⟫ ∂μ)
  rw [integral_map hM.aemeasurable hf.aestronglyMeasurable]
  calc
    _ = ∫ x,phase ⟪ξ,c⟫*phase ⟪τ•ξ,x⟫ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [f]
      rw [inner_add_right,phase_add,real_inner_smul_right,real_inner_smul_left]
    _ = _ := integral_const_mul _ _

theorem affine_convolved_charFun_norm [SecondCountableTopology V] (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c : V) (τ : ℝ) (ξ : V) :
    ‖NormSquareFourier.charFun (affineLaw (convolveLaw μ ν) c τ) ξ‖ =
      ‖NormSquareFourier.charFun μ (τ•ξ)‖*‖NormSquareFourier.charFun ν (τ•ξ)‖ := by
  rw [charFun_affineLaw,charFun_convolveLaw,norm_mul,phase_norm,one_mul,norm_mul]

end MultiplicativeConvolutions.MeasureLawFourier
