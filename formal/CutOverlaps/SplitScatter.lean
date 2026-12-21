import CutOverlaps.SplitAnchor

/-! Revealing a finite label multiplies the mean
within-cell dispersion by at most two. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell
open Split

variable {E L D : Type*} [PseudoMetricSpace E] (p : Law E) (f : E → L)

theorem refinement (q : Law E) (support : ∀ i, ∃ j, q.value i = p.value j) :
    scatter q f ≤ 2 * ∑ i, q.weight i * moment p f (q.value i) := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (local_bound p f q support i) (q.positive i).le).trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib,tower,two_mul]

theorem refined (σ : Fin p.size → D) :
    ∑ t : Tags σ, mass p σ t * scatter (child p σ t) f ≤ 2 * scatter p f := by
  have cover (t : Tags σ) (i : Fin (child p σ t).size) :
      ∃ j, (child p σ t).value i = p.value j := ⟨atIndex σ t i,rfl⟩
  refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (refinement p f _ (cover t)) (pos p σ t).le).trans_eq ?_
  simp_rw [mul_left_comm (mass p σ _) 2]
  rw [←mul_sum]
  exact congrArg (2 * ·) (Split.average p σ (fun i => moment p f (p.value i)))

end CutOverlaps.Dictionary.Cell
