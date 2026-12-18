import ConditionalPowers.AffineModeBounds
import ConditionalPowers.OperatorDecay
import ConditionalPowers.StoppedCellPhase

/-! Joint measurability of the kernel expression with an actual affine
tail observation and transverse wave. -/
noncomputable section
namespace ConditionalPowers.JointCellKernel
open MeasureTheory GaussianPairs ObservedGaussian OperatorDecay
variable {X V W Y I : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace W]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology V] [SecondCountableTopology Y]

theorem measurable_affine_kernel
    (μ : Measure X) [IsFiniteMeasure μ]
    (P : I→X→V) (hP : ∀ i, Measurable (P i)) (T : I→X→W→L[ℝ] V)
    (hT : ∀ i,Measurable (fun z : W×X=>T i z.2 z.1))
    (p : I→ℝ) (K : V→W→I→ℂ)
    (hK : ∀ i, Measurable (fun z : V×W=>K z.1 z.2 i)) :
    Measurable (fun z : V×W=>applyKernel p (K z.1)
      (fun i=>observedTransform μ (fun x=>P i x+T i x z.2) 1 z.1) z.2) := by
  unfold applyKernel
  apply Finset.measurable_sum
  intro i _
  refine (measurable_const.mul (hK i)).mul ?_
  simp only [observedTransform,Pi.one_apply,one_mul]
  have hE : Measurable (fun z : (V×W)×X=>wave z.1.1 (P i z.2+T i z.2 z.1.2)) :=
    continuous_wave_pair.measurable.comp
      (measurable_fst.fst.prodMk ((hP i).comp measurable_snd |>.add
        ((hT i).comp (measurable_fst.snd.prodMk measurable_snd))))
  exact (hE.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

omit [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem measurable_transverse_kernel
    (obs : V×W→Y) (hobs : Measurable obs) (Z : I→Y)
    (fort : I→V) (M : ℝ) (i : I) :
    Measurable (fun z : V×W=>wave (M • obs z) (Z i)*wave z.1 (fort i)) :=
  (continuous_wave_pair.measurable.comp ((measurable_const.smul hobs).prodMk measurable_const)).mul
    (continuous_wave_pair.measurable.comp (measurable_fst.prodMk measurable_const))

end ConditionalPowers.JointCellKernel
