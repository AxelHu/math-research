import CutOverlaps.AngleAtoms

/-! Heavy children are counted separately inside each coarse
atom. The estimate makes no positivity assumption on that atom. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Angles
open Components Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Cells Ω} {t : ℝ} {U : Set Ω}

def children (μ : Measure Ω) (X : Cells Ω) (t : ℝ) (U : Set Ω) :=
  X.parts.filter (fun V => tolerance t * μ.real U < μ.real (U ∩ V))

theorem heavy_child {y : Ω} (h : y ∈ heavy μ X Y t) :
    X.atPoint y ∈ children μ X t (Y.atPoint y) :=
  Finset.mem_filter.mpr ⟨X.finite.mem_toFinset.mpr (mem_range_self y),h⟩

theorem child_count (μ : Measure Ω) [IsFiniteMeasure μ] (X : Cells Ω) (t : ℝ)
    (U : Set Ω) (valid : MeasurableSet U) : (children μ X t U).card * tolerance t ≤ 1 := by
  by_cases good : 0 < μ.real U
  · have one := X.mass_sum μ valid
    let C := children μ X t U
    have bound : ∑ _ ∈ C, tolerance t * μ.real U ≤ μ.real U := by
      refine le_trans ?_ one.le
      refine (Finset.sum_le_sum (g := fun V => μ.real (U ∩ V))
        (fun V hV => (Finset.mem_filter.mp hV).2.le)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => measureReal_nonneg)
    rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc] at bound
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact bound) good
  · have zero := le_antisymm (not_lt.mp good) measureReal_nonneg
    have empty : children μ X t U = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro V hV
      have less := (Finset.mem_filter.mp hV).2
      rw [zero,mul_zero] at less
      exact less.not_ge ((measureReal_mono inter_subset_left).trans_eq zero)
    rw [empty]
    simp

end CutOverlaps.Angles
