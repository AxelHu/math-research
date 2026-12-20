import SharpRemainder.Step
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Passage from the local inequality to the sum over the whole orbit. -/

open Filter Topology
namespace SharpRemainder

variable {x : ℕ → Data} {L w : ℕ → ℝ}

theorem telescoping (h : ∀ n, Step (x n) (x (n+1)) (L n) (w n))
    (n : ℕ) : potential (x 0) + (L 0 - logPartial (x 0)) ≤
      ∑ i ∈ Finset.range (n+1), L i + potential (x (n+1)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have hp := mul_nonneg (mul_nonneg (sq_nonneg (x 0).r) (x 0).P_nonneg) (h 0).pos
    linarith [(h 0).loss]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.trans (by linarith [(h (n+1)).potential_le])

theorem lower {S : ℝ} (h : ∀ n, Step (x n) (x (n+1)) (L n) (w n))
    (hx : 0 < (x 0).E) (hs : HasSum L S)
    (hend : Tendsto (fun n => potential (x n)) atTop (𝓝 0)) :
    11/54 * (x 0).r^2*(x 0).A < S-(x 0).A-(x 0).B := by
  have ht := (hs.tendsto_sum_nat.add hend).comp (tendsto_add_atTop_nat 1)
  have hp := ge_of_tendsto ht (Eventually.of_forall (telescoping h))
  unfold potential at hp
  linarith [(h 0).strict hx]

end SharpRemainder
