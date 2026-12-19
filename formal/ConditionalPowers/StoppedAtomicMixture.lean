import ConditionalPowers.StoppedDoubleDeletion
import ConditionalPowers.CellSupport
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedAtomicMixture
open StoppedDoubleDeletion DyadicEnergy StoppedCellPhase
variable {I X V : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableSpace V]

omit [MeasurableSingletonClass I] in
theorem atomic_finite (w : I→ℝ) : IsFiniteMeasure (atomic (fun i=>ENNReal.ofReal (w i)) (id:I→I)) :=
  ⟨by
    unfold atomic
    simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    exact ENNReal.sum_lt_top.mpr (fun i _=>ENNReal.ofReal_lt_top)⟩

omit [MeasurableSingletonClass I] in
/-- The finite mixture is exactly the pushforward of the actual atomic
prefix law times the common independent tail. Colliding prefixes are fine. -/
theorem law (w : I→ℝ) (τ : Measure X) [SFinite τ] (F : I×X→V) (hF : Measurable F) :
    mixture w τ (fun i x=>F (i,x)) = ((atomic (fun i=>ENNReal.ofReal (w i)) (id:I→I)).prod τ).map F := by
  classical
  unfold atomic
  rw [←Measure.sum_fintype,Measure.prod_sum_left,Measure.map_sum hF.aemeasurable,Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.prod_smul_left,Measure.dirac_prod,Measure.map_smul,Measure.map_map hF measurable_prodMk_left]
  rfl

/-- Applied to the paper's affine stopping cell with the original normalization. -/
theorem cell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V]
    (w : I→ℝ) (τ : Measure X) [SFinite τ] (b : I→F) (v : I→X→F)
    (hv : Measurable (Function.uncurry v)) (P U : F→L[ℝ] V) (M : ℝ) :
    mixture w τ (fun i x=>(P+M⁻¹ • U) (b i+M⁻¹ • v i x)) =
      cellLaw (atomic (fun i=>ENNReal.ofReal (w i)) id) τ b v P U M := by
  exact law w τ _ ((P+M⁻¹ • U).continuous.measurable.comp
    (((measurable_of_finite b).comp measurable_fst).add (measurable_const.smul hv)))

#print axioms cell
end ConditionalPowers.StoppedAtomicMixture
