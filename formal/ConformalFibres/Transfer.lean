import ConformalFibres.Charts

/-! From rescaled cylinder densities to mutual absolute continuity and
the support of the actual Mathlib conditional distribution. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

namespace ChartBounds

variable {Ω X Y : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y]
  {P : Measure Ω} {π : Ω → X} {F : X → Y} {R : Set X} {m : Measure Y}
  (d : ChartBounds P π F R m)

variable [IsFiniteMeasure P]

theorem cell_ac (i : ℕ) : (P.restrict (d.cylinder i)).map (F ∘ π) ≪ m := by
  intro A hm
  have h := withDensity_absolutelyContinuous m (d.density i) hm
  rw [d.normalized, Measure.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))

variable [BorelSpace Ω] [BorelSpace Y] [P.IsOpenPosMeasure] [NoAtoms m]

theorem descendant_bounds (i : ℕ) {y : Y} (hy : y ∈ (F ∘ π) '' d.cylinder i) :
    DescendantsAt m ((P.restrict (d.cylinder i)).map (F ∘ π)) y := by
  obtain ⟨ω, hω, rfl⟩ := hy
  obtain ⟨a, ha, ha'⟩ := d.shrinking i hω
  obtain ⟨p, q, C, hpq, hC, hLp⟩ := d.moment i
  refine ⟨p, q, C, fun n => d.diameter (a n), fun n => d.density (a n),
    hpq, hC, ha, ?_⟩
  intro n
  have hx := mem_image_of_mem (F ∘ π) (ha' n).1
  refine ⟨d.measurable _, ?_, d.normalized_ball _ hx, hLp _ (ha' n).2 _ hx⟩
  have hac := (Measure.restrict_mono_set P (ha' n).2).absolutelyContinuous.map
    (d.continuousObservation.comp d.continuousCode).measurable
  intro A h
  rw [d.normalized, Measure.smul_apply, hac h, smul_zero]

variable [MeasurableSpace X] [BorelSpace X]

def toRegularCoding : RegularCoding P π F R m where
  cylinder := d.cylinder
  measurableCode := d.continuousCode.measurable
  measurableObservation := d.continuousObservation.measurable
  regular := d.regular
  hit := fun x _ => d.onto x
  inside := d.inside
  refineAt := by
    intro U hU ω hω hR
    obtain ⟨i, hi, hs⟩ := d.basis ω hR (π ⁻¹' U) (hU.preimage d.continuousCode) hω
    exact ⟨i, hi, image_subset_iff.mpr hs⟩
  measurableImage := fun i => (d.compact_image i).measurableSet
  dominated := d.cell_ac
  descendants := fun i _ h => d.descendant_bounds i h

variable [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  [IsLocallyFiniteMeasure m]

include d

/-- Mutual absolute continuity on the image of every regular open piece. -/
theorem open_equivalence {U : Set X} (hU : IsOpen U) :
    ((P.map π).restrict U).map F ≪ m.restrict (F '' (U ∩ R)) ∧
    m.restrict (F '' (U ∩ R)) ≪ ((P.map π).restrict U).map F :=
  ⟨d.toRegularCoding.open_push_ac hU, d.toRegularCoding.open_push_reverse_ac hU⟩

theorem image_equivalence :
    (P.map π).map F ≪ m.restrict (F '' R) ∧
    m.restrict (F '' R) ≪ (P.map π).map F := by
  simpa using d.open_equivalence isOpen_univ

variable [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]

/-- Geometric formula for a regular conditional probability, with the
closure taken in X after restricting to the fibre. -/
theorem support_formula :
    ∀ᵐ y ∂(P.map π).map F,
      (condDistrib id F (P.map π) y).support = closure (R ∩ F ⁻¹' {y}) :=
  regular_condDistrib_support d.toRegularCoding

omit d in
theorem full_support_formula (d' : ChartBounds P π F univ m) :
    ∀ᵐ y ∂(P.map π).map F,
      (condDistrib id F (P.map π) y).support = F ⁻¹' {y} :=
  full_condDistrib_support d'.toRegularCoding d'.continuousObservation

end ChartBounds
end ConformalFibres
