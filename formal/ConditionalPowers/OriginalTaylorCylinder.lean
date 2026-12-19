import ConditionalPowers.OriginalTaylorBand
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
open scoped FourierTransform ENNReal
namespace ConditionalPowers.OriginalTaylorCylinder
open OriginalAffineBandScale LocalizedTail BandDeletion PhysicalBandDensity ComplexTransferBand
variable {V X ι:Type*} [Fintype ι] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- The actual transfer band after Taylor expansion on a stopped
cylinder. The Fourier cutoff, physical change of scale, and the cost of
the nonlinear remainder all come from the proved lemmas. -/
theorem choose (basis:OrthonormalBasis ι ℝ V):
    ∃ (φ:SchwartzMap V ℝ) (g:SchwartzMap V ℂ) (L:ℝ≥0∞),(∫ x,φ x)=1 ∧ L<∞ ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧
      ∀ (μ:Measure X) [IsFiniteMeasure μ] (F Q:X→V),Measurable F → Measurable Q →
      ∀ (z:V) (h A:ℝ),0<h → 0<A → ∀ τ:ℝ≥0∞,(∀ x,‖z+h • Q x-F x‖ₑ≤τ) →
        bandNorm (delta φ A) (μ.map F)≤bandNorm (dilated (𝓕⁻ (g:V→ℂ)) (A*h)) (μ.map Q)+
          L*ENNReal.ofReal A*τ*μ univ:=by
  obtain ⟨ψ,g,hψ,hg,hs,hid⟩:=OriginalTransferFrequency.choose basis
  let φ:=realPart ψ
  let L:=3*(∫⁻ z,‖fderiv ℝ φ z‖ₑ)
  refine ⟨φ,g,L,unit ψ hψ,ENNReal.mul_lt_top (by norm_num) (SchwartzTranslation.derivative_finite φ),hg,hs,?_⟩
  intro μ _ F Q hF hQ z h A hh hA τ ht
  let t:=fun y:V=>z+h • y
  have mt:Measurable t:=measurable_const.add (measurable_const.smul measurable_id)
  have step:=OriginalTaylorBand.delta_le μ φ F (t ∘ Q) hF (mt.comp hQ) τ ht A hA
  have em:(μ.map Q).map t=μ.map (t ∘ Q):=Measure.map_map mt hQ
  rw [←em] at step
  refine step.trans (add_le_add ?_ le_rfl)
  apply (ComplexTransferBand.lower ψ _ A).trans
  have e:diff ψ A=dilated (𝓕⁻ (g:V→ℂ)) A:=funext (hid A)
  rw [e]
  exact (OriginalAffineBandScale.scale (𝓕⁻ (g:V→ℂ)) (by rw [←SchwartzMap.fourierInv_coe];exact (𝓕⁻ g:SchwartzMap V ℂ).continuous.measurable) (μ.map Q) z A h hh).le
#print axioms choose
end ConditionalPowers.OriginalTaylorCylinder
