import CutOverlaps.Fraction
import CutOverlaps.CellProjection
import Mathlib.Probability.Kernel.CondDistrib

/-! Regular conditional path laws given a measured coordinate.
The finite cell through a sampled path has positive conditional
mass almost surely, including at non-atomic coordinate values. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.Slice
open Cells

variable {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Z}
    (mY : Measurable Y)

abbrev posterior (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Z) :=
  condDistrib id Y μ

include mY in
theorem conditional_ae {P : Ω → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂μ.map Y, ∀ᵐ x ∂posterior μ Y z, P x := by
  apply Measure.ae_ae_of_ae_comp
  rw [posterior,condDistrib_comp_map mY.aemeasurable measurable_id.aemeasurable,Measure.map_id]
  exact h

include mY in
theorem realized [MeasurableEq Z] :
    ∀ᵐ z ∂μ.map Y, ∀ᵐ x ∂posterior μ Y z, Y x = z := by
  apply Measure.ae_ae_of_ae_compProd (p := fun pair : Z × Ω => Y pair.2 = pair.1)
  rw [posterior,compProd_map_condDistrib measurable_id.aemeasurable]
  apply (ae_map_iff (mY.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (mY.comp measurable_snd) measurable_fst)).mpr
  exact ae_of_all _ fun _ => rfl

include mY in
theorem charges_self {U : Set Ω} (mU : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → 0 < (posterior μ Y (Y x)).real U := by
  let P := fun p : Z × Ω => p.2 ∈ U → 0 < (posterior μ Y p.1).real U
  have mp : MeasurableSet {p | P p} := by
    apply MeasurableSet.imp (mU.preimage measurable_snd)
    exact measurableSet_lt measurable_const
      (((Kernel.measurable_coe (posterior μ Y) mU).comp measurable_fst).ennreal_toReal)
  have law : ∀ᵐ p ∂(μ.map Y ⊗ₘ posterior μ Y), P p := by
    apply Measure.ae_compProd_of_ae_ae mp
    refine ae_of_all _ fun z => ?_
    by_cases h : (posterior μ Y z) U = 0
    · filter_upwards [show ∀ᵐ x ∂posterior μ Y z, x ∉ U from by simpa [ae_iff] using h]
        with x hx using fun hit => False.elim (hx hit)
    exact ae_of_all _ fun _ _ => ENNReal.toReal_pos h (measure_ne_top _ _)
  rw [posterior,compProd_map_condDistrib measurable_id.aemeasurable] at law
  exact (ae_map_iff (mY.prodMk measurable_id).aemeasurable mp).mp law

include mY in
theorem live (G : Cells Ω) :
    ∀ᵐ x ∂μ, 0 < (posterior μ Y (Y x)).real (G.atPoint x) := by
  have h : ∀ᵐ x ∂μ, ∀ U : ↥G.parts, x ∈ U.val →
      0 < (posterior μ Y (Y x)).real U.val :=
    ae_all_iff.mpr fun U => charges_self mY (G.part_meas U.property)
  filter_upwards [h] with x hx
  exact hx ⟨_,G.finite.mem_toFinset.mpr (mem_range_self x)⟩ (G.mem x)


end CutOverlaps.Slice
