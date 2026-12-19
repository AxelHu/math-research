import ConditionalPowers.StoppedDrift
import ConditionalPowers.CellSupport
import ConditionalPowers.StoppedAtomicMixture
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ConditionalPowers.StoppedGeometryInputs
open StoppedCellPhase StoppedAtomicMixture StoppedDoubleDeletion
variable {I E V W X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- A bounded linear parameter family, bounded supported tail and one
true grid cell give the affine Fourier-series data and the physical support
at I/M. There is no separate energy or spatial-localization hypothesis. -/
theorem data (M : ℝ) (hM : 1≤M) (τ : Measure X) [IsFiniteMeasure τ] (hτ : τ univ≤1)
    (w : I→ℝ) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i≤1)
    (b : I→E) (v : I→X→E) (hv : Measurable (Function.uncurry v))
    (P : E→L[ℝ] V) (U : W→L[ℝ](E→L[ℝ]V)) (B : W→L[ℝ](V→L[ℝ]V)) (I₀ : V)
    (Ru Rb Rv D KP KU KB : ℝ) (hRu : 0≤Ru) (hRv : 0≤Rv) (hD : 0≤D)
    (hP : ‖P‖≤KP) (hU : ‖U‖≤KU) (hB : ‖B‖≤KB)
    (hb : ∀ i,‖b i‖≤Rb) (hvb : ∀ i x,‖v i x‖≤Rv) (hcell : ∀ i,‖M • P (b i)-I₀‖≤D)
    (σ : Measure W) (hσ : ∀ᵐ u ∂σ,‖u‖≤Ru) :
    (∃ (T₁ : I→X→W→L[ℝ] V) (A₁ : I→V→ℝ),
      (∀ i x u,T₁ i x u=M⁻¹ • U u (v i x)+M⁻¹ • B u (M • P (b i)-I₀)) ∧
      (∀ i,Measurable (fun z : W×X=>T₁ i z.2 z.1)) ∧
      (∀ i ζ,Measurable (fun x=>(T₁ i x).adjoint ζ)) ∧
      (∀ i x,‖T₁ i x‖≤(KU*Rv+KB*D)/M) ∧ (∀ i ζ x,‖(T₁ i x).adjoint ζ‖≤A₁ i ζ)) ∧
    (∀ᵐ u ∂σ, ∀ᵐ y ∂mixture w τ (fun i x=>(P+M⁻¹ • U u) (b i+M⁻¹ • v i x)),
       dist y (M⁻¹ • I₀)≤(D+KU*Ru*Rb+KP*Rv+KU*Ru*Rv)/M) := by
  have hMp : 0<M := by linarith
  let z := fun i=>M • P (b i)-I₀
  let T₁ := fun (i:I) (x:X)=>StoppedDrift.variation U B M (v i x) (z i)
  have he (i:I) := StoppedDrift.data U B M hMp (v i) (hv.comp (measurable_const.prodMk measurable_id))
    (z i) Rv D (hvb i) (hcell i)
  have hK : (‖U‖*Rv+‖B‖*D)/M ≤ (KU*Rv+KB*D)/M :=
    div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hU hRv)
      (mul_le_mul_of_nonneg_right hB hD)) hMp.le
  refine ⟨⟨T₁,fun _ ζ=>((KU*Rv+KB*D)/M)*‖ζ‖,fun i=>(he i).1,fun i=>(he i).2.1,
    fun i=>(he i).2.2.1,fun i x=>((he i).2.2.2.1 x).trans hK,fun i ζ x=>
      ((he i).2.2.2.2 ζ x).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩,?_⟩
  filter_upwards [hσ] with u hu
  rw [StoppedAtomicMixture.cell w τ b v hv]
  have hUu : ‖U u‖≤KU*Ru := (U.le_opNorm u).trans (mul_le_mul hU hu (norm_nonneg _) (U.opNorm_nonneg.trans hU))
  apply (CellSupport.actual_cell_support w hw hw1 τ hτ b v hv P (U u) I₀ hM hcell ?_ ?_ ?_).2
  · intro i
    exact ((U u).le_opNorm _).trans (mul_le_mul hUu (hb i) (norm_nonneg _) (mul_nonneg (U.opNorm_nonneg.trans hU) hRu))
  · intro i x
    exact (P.le_opNorm _).trans (mul_le_mul hP (hvb i x) (norm_nonneg _) (P.opNorm_nonneg.trans hP))
  · intro i x
    exact ((U u).le_opNorm _).trans (mul_le_mul hUu (hvb i x) (norm_nonneg _) (mul_nonneg (U.opNorm_nonneg.trans hU) hRu))

#print axioms data
end ConditionalPowers.StoppedGeometryInputs
