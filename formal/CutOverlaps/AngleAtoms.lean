import CutOverlaps.ClusterScale
import CutOverlaps.Flags

/-! Conditional cell thresholds used both for the heavy input
children and for the angle flag. Null conditioning cells are allowed. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Angles
open Components Cells

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Cells Ω} {μ : Measure Ω}
    {t : ℝ}

theorem cells_measurable (P : Cells Ω) {E : Set Ω}
    (stable : ∀ x ∈ E, P.atPoint x ⊆ E) : MeasurableSet E := by
  let parts := P.parts.filter (fun U => U ⊆ E)
  have eq : E = ⋃ U ∈ parts, U := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion₂.mpr ⟨P.atPoint x,Finset.mem_filter.mpr
        ⟨P.finite.mem_toFinset.mpr (mem_range_self x),stable x hx⟩,P.mem x⟩
    intro hx
    obtain ⟨U,hU,inU⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hU).2 inU
  rw [eq]
  exact parts.measurableSet_biUnion fun _ h => P.part_meas (Finset.mem_filter.mp h).1

def heavy (μ : Measure Ω) (X Y : Cells Ω) (t : ℝ) :=
  {x | tolerance t * μ.real (Y.atPoint x) < μ.real ((Y.pair X).atPoint x)}

theorem heavy_contains (x : Ω) (hx : x ∈ heavy μ X Y t) :
    (Y.pair X).atPoint x ⊆ heavy μ X Y t := by
  intro y hy
  unfold heavy
  rw [mem_setOf_eq,Y.stable hy.1,(Y.pair X).stable hy]
  exact hx

theorem heavy_measurable (μ : Measure Ω) (X Y : Cells Ω) (t : ℝ) :
    MeasurableSet (heavy μ X Y t) :=
  cells_measurable (Y.pair X) heavy_contains

variable [IsFiniteMeasure μ]

theorem live_ae (μ : Measure Ω) [IsFiniteMeasure μ] (P : Cells Ω) :
    ∀ᵐ x ∂μ, 0 < μ.real (P.atPoint x) := by
  let E := {x | ¬ 0 < μ.real (P.atPoint x)}
  have meas : MeasurableSet E := by
    apply cells_measurable P
    intro x hx y hy
    change ¬ 0 < μ.real (P.atPoint y)
    rw [P.stable hy]
    exact hx
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
  rw [←P.mass_sum μ meas]
  refine Finset.sum_eq_zero fun U hU => ?_
  rcases (E ∩ U).eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,measureReal_empty]
  have zero : ¬ 0 < μ.real (P.atPoint x) := hx.1
  rw [P.eq_of_mem hU hx.2] at zero
  exact le_antisymm ((measureReal_mono inter_subset_right).trans (not_lt.mp zero))
    measureReal_nonneg

end CutOverlaps.Angles
