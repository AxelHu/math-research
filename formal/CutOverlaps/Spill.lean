import CutOverlaps.Cells

/-! Markov's inequality inside every word cell. The spill
depends only on the word and the short continuation. Its event
is fixed before the random grid translation is added. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Grid
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W H : Cells Ω} {B : Set Ω} {t : ℝ}

def spill (μ : Measure Ω) (C : Cells Ω) (B : Set Ω) (t : ℝ) :=
  {x | t * μ.real (C.atPoint x) < μ.real (B ∩ C.atPoint x)}

theorem spill_measurable (μ : Measure Ω) (C : Cells Ω) (B : Set Ω) (t : ℝ) :
    MeasurableSet (spill μ C B t) := by
  classical
  let good := C.parts.filter (fun U => t * μ.real U < μ.real (B ∩ U))
  have eq : spill μ C B t = ⋃ U ∈ good, U := by
    ext x
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨C.atPoint x,Finset.mem_filter.mpr
        ⟨C.finite.mem_toFinset.mpr (mem_range_self x),h⟩,C.mem x⟩
    · intro h
      obtain ⟨U,hU,hx⟩ := mem_iUnion₂.mp h
      obtain ⟨mem,low⟩ := Finset.mem_filter.mp hU
      rw [←C.eq_of_mem mem hx] at low
      exact low
  rw [eq]
  exact good.measurableSet_biUnion (fun _ h => C.part_meas (Finset.mem_filter.mp h).1)

omit [IsFiniteMeasure μ] in
theorem spill_stable {C : Cells Ω} {x y : Ω} (same : y ∈ C.atPoint x) :
    y ∈ spill μ C B t ↔ x ∈ spill μ C B t := by
  simp only [spill,mem_setOf_eq,C.stable same]

theorem spill_price (W H : Cells Ω) (mB : MeasurableSet B) (ht : 0 ≤ t) (x : Ω) :
    t * μ.real (W.atPoint x ∩ spill μ (W.pair H) B t) ≤ μ.real (B ∩ W.atPoint x) := by
  let U := W.atPoint x
  let Z := spill μ (W.pair H) B t
  rw [←H.mass_sum μ ((W.meas x).inter (spill_measurable _ _ _ _)),
    ←H.mass_sum μ (mB.inter (W.meas x)),Finset.mul_sum]
  refine Finset.sum_le_sum fun V hV => ?_
  rcases ((U ∩ Z) ∩ V).eq_empty_or_nonempty with z|⟨y,hy⟩
  · change t * μ.real ((U ∩ Z) ∩ V) ≤ _
    rw [z,measureReal_empty,mul_zero]
    exact measureReal_nonneg
  have low : t * μ.real ((W.pair H).atPoint y) <
      μ.real (B ∩ (W.pair H).atPoint y) := hy.1.2
  rw [show (W.pair H).atPoint y = W.atPoint x ∩ V from
    congrArg₂ (· ∩ ·) (W.stable hy.1.1) (H.eq_of_mem hV hy.2),←inter_assoc] at low
  exact (mul_le_mul_of_nonneg_left
    (measureReal_mono (show (U ∩ Z) ∩ V ⊆ U ∩ V from fun _ h => ⟨h.1.1,h.2⟩)) ht).trans low.le

end CutOverlaps.Grid
