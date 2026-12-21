import ConformalFibres.Density

/-! Countable symbolic covers. The geometry is expressed on the code space, so
different cylinders can have intersecting images or even coincide there. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [TopologicalSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]

/-- An enumeration of regular cylinders. The restricted code measures are
unnormalized. Normalized estimates are required only on descendants. -/
structure RegularCoding (P : Measure Ω) (π : Ω → X) (F : X → Y)
    (R : Set X) (m : Measure Y) where
  cylinder : ℕ → Set Ω
  measurableCode : Measurable π
  measurableObservation : Measurable F
  regular : ∀ᵐ ω ∂P, π ω ∈ R
  hit : ∀ x ∈ R, ∃ ω, π ω = x
  inside : ∀ i, π '' cylinder i ⊆ R
  refineAt : ∀ (U : Set X), IsOpen U → ∀ ω, π ω ∈ U → π ω ∈ R →
    ∃ i, ω ∈ cylinder i ∧ π '' cylinder i ⊆ U
  measurableImage : ∀ i, MeasurableSet ((F ∘ π) '' cylinder i)
  dominated : ∀ i, (P.restrict (cylinder i)).map (F ∘ π) ≪ m
  descendants : ∀ i, ∀ y ∈ (F ∘ π) '' cylinder i,
    DescendantsAt m ((P.restrict (cylinder i)).map (F ∘ π)) y

namespace RegularCoding

variable {P : Measure Ω} {π : Ω → X} {F : X → Y} {R : Set X} {m : Measure Y}
  (d : RegularCoding P π F R m)

theorem open_image_cover {U : Set X} (hU : IsOpen U) :
    F '' (U ∩ R) =
      ⋃ i : {i // π '' d.cylinder i ⊆ U}, (F ∘ π) '' d.cylinder i.val := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hR⟩, rfl⟩
    obtain ⟨ω, rfl⟩ := d.hit x hR
    obtain ⟨i, hi, hs⟩ := d.refineAt U hU ω hx hR
    exact mem_iUnion.mpr ⟨⟨i, hs⟩, ω, hi, rfl⟩
  · intro hy
    obtain ⟨i, ω, hω, rfl⟩ := mem_iUnion.mp hy
    have hx : π ω ∈ π '' d.cylinder i.val := mem_image_of_mem π hω
    exact ⟨π ω, ⟨i.property hx, d.inside i.val hx⟩, rfl⟩

include d

theorem open_image_measurable {U : Set X} (hU : IsOpen U) :
    MeasurableSet (F '' (U ∩ R)) := by
  rw [d.open_image_cover hU]
  exact MeasurableSet.iUnion (fun i => d.measurableImage i.val)

/-- The regular coding covers the original measure up to a null set.
There is no assumption about disjointness of the cylinders. -/
theorem output_ac : (P.map π).map F ≪ m := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hm
  rw [Measure.map_apply d.measurableObservation hA,
      Measure.map_apply d.measurableCode (d.measurableObservation hA)]
  have hi : ∀ᵐ ω ∂P, ∀ i, ω ∉ (F ∘ π) ⁻¹' A ∩ d.cylinder i := by
    apply ae_all_iff.mpr
    intro i
    have hh := d.dominated i hm
    have obs := d.measurableObservation.comp d.measurableCode
    rw [Measure.map_apply obs hA, Measure.restrict_apply (obs hA)] at hh
    exact measure_eq_zero_iff_ae_notMem.mp hh
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hi, d.regular] with ω hω hR
  obtain ⟨i, hmem, _⟩ := d.refineAt univ isOpen_univ ω (mem_univ _) hR
  exact fun h => hω i ⟨h, hmem⟩

variable [OpensMeasurableSpace X]

theorem open_push_apply {U : Set X} (hU : IsOpen U)
    {A : Set Y} (hA : MeasurableSet A) :
    ((P.map π).restrict U).map F A = P ((F ∘ π) ⁻¹' A ∩ π ⁻¹' U) := by
  rw [Measure.map_apply d.measurableObservation hA,
      Measure.restrict_apply (d.measurableObservation hA),
      Measure.map_apply d.measurableCode
        ((d.measurableObservation hA).inter hU.measurableSet)]
  rfl

theorem open_push_ac {U : Set X} (hU : IsOpen U) :
    ((P.map π).restrict U).map F ≪ m.restrict (F '' (U ∩ R)) := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hm
  rw [Measure.restrict_apply hA] at hm
  have hB := hA.inter (d.open_image_measurable hU)
  have hzero := d.output_ac hm
  rw [Measure.map_apply d.measurableObservation hB,
      Measure.map_apply d.measurableCode (d.measurableObservation hB),
      measure_eq_zero_iff_ae_notMem] at hzero
  rw [d.open_push_apply hU hA, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hzero, d.regular] with ω hω hR
  rintro ⟨hAω, hUω⟩
  exact hω ⟨hAω, π ω, ⟨hUω, hR⟩, rfl⟩

variable [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  [IsLocallyFiniteMeasure m]

theorem open_push_reverse_ac {U : Set X} (hU : IsOpen U) :
    m.restrict (F '' (U ∩ R)) ≪ ((P.map π).restrict U).map F := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [d.open_push_apply hU hA] at hnull
  rw [Measure.restrict_apply hA, d.open_image_cover hU, inter_iUnion]
  apply measure_iUnion_null
  intro i
  have obs := d.measurableObservation.comp d.measurableCode
  have hn : (P.restrict (d.cylinder i.val)).map (F ∘ π) A = 0 := by
    rw [Measure.map_apply obs hA, Measure.restrict_apply (obs hA)]
    exact measure_mono_null (inter_subset_inter_right _ (image_subset_iff.mp i.property)) hnull
  have hh := image_restrict_ac (d.descendants i.val) hn
  rwa [Measure.restrict_apply hA] at hh

end RegularCoding
end ConformalFibres
