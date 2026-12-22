import CutOverlaps.PairSliceKernel

/-! Changing the conditioning coordinate by a measurable embedding
and mapping the outcome. No measurability of a dimension predicate
on the space of probability measures is needed. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.Slice
open Cells
variable {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Z}
    (mY : Measurable Y)

variable {X V : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace V] {k : Z → V} (mk : MeasurableEmbedding k)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include mY mk in
theorem change_variable {u : Ω → X} (mu : Measurable u) :
    ∀ᵐ z ∂μ.map Y, condDistrib u Y μ z = condDistrib u (k ∘ Y) μ (k z) := by
  let K := condDistrib u (k ∘ Y) μ
  change condDistrib u Y μ =ᵐ[μ.map Y] K.comap k mk.measurable
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mY mu
  apply Measure.ext_prod
  intro S T mS mT
  rw [Measure.map_apply (mY.prodMk mu) (mS.prod mT),Measure.compProd_apply_prod mS mT,
    setLIntegral_map mS (Kernel.measurable_coe _ mT) mY]
  have eq := setLIntegral_preimage_condDistrib (μ := μ) (mk.measurable.comp mY)
    mu.aemeasurable mT (mk.measurableSet_image' mS)
  rw [preimage_comp,preimage_image_eq _ mk.injective] at eq
  exact eq.symm

include mY mk in
theorem transport {u : Ω → X} (mu : Measurable u) {P : X → V} (mP : Measurable P)
    (eq : P ∘ u = k ∘ Y) :
    ∀ᵐ z ∂μ.map Y, condDistrib id P (μ.map u) (k z) = (posterior μ Y z).map u := by
  have law : ∀ᵐ v ∂μ.map (P ∘ u), condDistrib id P (μ.map u) v = condDistrib u (P ∘ u) μ v :=
    condDistrib_map (X := P) (Y := id) mP.aemeasurable measurable_id.aemeasurable
      mu.aemeasurable
  rw [eq,←Measure.map_map mk.measurable mY,mk.ae_map_iff] at law
  filter_upwards [law,change_variable (μ := μ) mY mk mu,
    condDistrib_comp Y (μ := μ) measurable_id.aemeasurable mu] with z hz eq₁ eq₂
  exact (hz.trans eq₁.symm).trans (eq₂.trans (Kernel.map_apply _ mu _))

include mY mk in
theorem on_fibres {u : Ω → X} (mu : Measurable u) {P : X → V} (mP : Measurable P)
    (eq : P ∘ u = k ∘ Y) {H : Measure X → Prop}
    (h : ∀ᵐ z ∂μ.map Y, H ((posterior μ Y z).map u)) :
    ∀ᵐ v ∂(μ.map u).map P, H (condDistrib id P (μ.map u) v) := by
  rw [Measure.map_map mP mu,eq,←Measure.map_map mk.measurable mY,mk.ae_map_iff]
  filter_upwards [h,transport (μ := μ) mY mk mu mP eq] with z hz same
  rw [same]
  exact hz


end CutOverlaps.Slice
