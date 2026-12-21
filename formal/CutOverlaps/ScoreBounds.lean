import CutOverlaps.SliceStep

/-! The score of each fixed finite pair of partitions has
bounded range. The bound can depend on that pair. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_value (P : Cells Ω) (f : Set Ω → ℝ) :
    Measurable (fun x => f (P.atPoint x)) := by
  intro E _
  rw [←P.cover ((fun x => f (P.atPoint x)) ⁻¹' E)]
  apply MeasurableSet.biUnion (Finset.countable_toSet _)
  intro U hU
  by_cases hit : f U ∈ E
  · have eq : (fun x => f (P.atPoint x)) ⁻¹' E ∩ U = U :=
      inter_eq_self_of_subset_right (fun x hx => by
        change f (P.atPoint x) ∈ E
        rwa [P.eq_of_mem hU hx])
    exact eq.symm ▸ P.part_meas hU
  · have eq : (fun x => f (P.atPoint x)) ⁻¹' E ∩ U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hs : f (P.atPoint x) ∈ E := hx.1
      exact hit (P.eq_of_mem hU hx.2 ▸ hs)
    rw [eq]
    exact MeasurableSet.empty

theorem bounded_value (P : Cells Ω) (f : Set Ω → ℝ) :
    ∃ M : ℝ, ∀ x, |f (P.atPoint x)| ≤ M := by
  obtain ⟨M,h⟩ := (P.finite.image (fun U => |f U|)).bddAbove
  exact ⟨M,fun x => h ⟨P.atPoint x,mem_range_self x,rfl⟩⟩

theorem measurable_score (μ : Measure Ω) (B : Set Ω) (X Y : Cells Ω) :
    Measurable (score μ B X Y) :=
  (measurable_value (Y.pair X) (fun U => bits (μ.real (B ∩ U)))).sub
    (measurable_value Y (fun U => bits (μ.real (B ∩ U))))

theorem bounded_score (μ : Measure Ω) (B : Set Ω) (X Y : Cells Ω) :
    ∃ M : ℝ, ∀ x, |score μ B X Y x| ≤ M := by
  let f := fun U => bits (μ.real (B ∩ U))
  obtain ⟨M,h⟩ := bounded_value (Y.pair X) f
  obtain ⟨N,g⟩ := bounded_value Y f
  exact ⟨M+N,fun x => (abs_sub _ _).trans (add_le_add (h x) (g x))⟩

end CutOverlaps.Cells

namespace CutOverlaps.Chunk
open Cells

variable {A : Type*} [MeasurableSpace A] (p : Process A) (W R : Cells (Path A))

theorem reward_measurable : Measurable (reward p W R) :=
  (measurable_score _ _ _ _).sub (measurable_score _ _ _ _)

theorem reward_bounded : ∃ M : ℝ, ∀ x, |reward p W R x| ≤ M := by
  obtain ⟨M,h⟩ := bounded_score p.law univ W (trivialCells A)
  obtain ⟨N,g⟩ := bounded_score p.law univ W R
  exact ⟨M+N,fun x => (abs_sub _ _).trans (add_le_add (h x) (g x))⟩

end CutOverlaps.Chunk
