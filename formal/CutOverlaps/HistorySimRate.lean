import CutOverlaps.HistorySimAction
import CutOverlaps.FirstReport

/-! Orthogonal products are determined by the letter counts even
when their rotations generate a dense subgroup. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
namespace Frame
variable {A : Type*} (q : Frame A)

open Finset in
theorem by_count [Fintype A] (n : ℕ) (x : Path A) :
    (∏ i ∈ range n, q.phase (x i)) = ∏ a, q.phase a ^ (Similarity.tally n x a).val := by
  have maps (i : ℕ) (_ : i ∈ range n) : x i ∈ Finset.univ := Finset.mem_univ _
  rw [←prod_fiberwise_of_maps_to maps]
  refine prod_congr rfl ?_
  intro a _
  refine Eq.trans (b := ∏ _ ∈ (range n).filter (fun i : ℕ => x i = a), q.phase a) ?_ ?_
  · exact prod_congr rfl fun i hi => congrArg q.phase (mem_filter.mp hi).2
  rw [prod_const]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable (p : Process A)

theorem phase_rate : rateOf q.orthogonal p = 0 := by
  refine le_antisymm ?_ (ge_of_tendsto (rate_limit q.orthogonal p)
    (Eventually.of_forall fun _ => div_nonneg
      (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)))
  refine le_of_tendsto_of_tendsto (rate_limit q.orthogonal p)
    (Similarity.negligible (Fintype.card A)) (Eventually.of_forall ?_)
  intro n
  have h : (Similarity.counts A n).refines (productLabel q.orthogonal n) := by
    intro x y hy
    rw [Similarity.counts_at] at hy
    change Similarity.tally n y = Similarity.tally n x at hy
    apply (product_eq _ _ _ _).mpr
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := embed.surjective z
    rw [q.phases,q.phases,q.by_count,q.by_count,hy]
  exact div_le_div_of_nonneg_right
    ((entropy_refinement p h).trans (Similarity.price p n)) (Nat.cast_nonneg n)

open Past.Quotient

theorem equality (hp : p.Positive) {D : ℝ} (exactDim : Ball.Exact (q.image p) D)
    (thin : D < 2) (gap : 1 ≤ D → properGap (q.image p) q.marker D) :
    rateOf q.letter p = D * Natural.chi p q.marker := by
  have zero := RatioMark.rate_maps p q.positive q.contract q.isometry (q.phase_rate p)
  have cap : D < (Fintype.card (Fin 2) : ℝ) := by simpa using thin
  have rare := (proper_result p q.clock q.bounded hp exactDim zero cap gap).2
  exact Similarity.equality hp q.positive q.contract q.isometry q.bounded (q.phase_rate p)
    exactDim rare

end Frame
end CutOverlaps.History.Sim
