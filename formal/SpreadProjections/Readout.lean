import SpreadProjections.Pinsker

/-! At most b+1 charges for each angular edge, read from coarse to fine. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


/-- The label at j is finer than the label at j+1. Every intermediate
observation lies between the two, without any assumptions on their mutual
order. Missing depths may be filled with the parent label. -/
structure ReverseTree (Ω H K : Type*) (J b : ℕ) where
  level : ℕ → Ω → H
  cut : ℕ → Fin (b+1) → Ω → K
  above : ∀ i < J, ∀ d, Refines (level (i+1)) (cut i d)
  below : ∀ i < J, ∀ d, Refines (cut i d) (level i)

namespace ReverseTree

variable {Ω H K : Type*} {J b : ℕ} (R : ReverseTree Ω H K J b)
  [Fintype Ω] [Fintype H] [Fintype K] (ν μ : Law Ω)

def readCost (i : ℕ) (d : Fin (b+1)) : Ω → ℝ :=
  ν.localCost μ (R.cut i d) (R.level i)

theorem read_charge (hac : ν.Dominated μ) {i} (hi : i < J) (d : Fin (b+1)) :
    ν.ev (R.readCost ν μ i d) ≤ ν.cost μ (R.level i) - ν.cost μ (R.level (i+1)) := by
  rw [readCost, ν.chain_rule μ hac (R.below i hi d)]
  exact sub_le_sub_left (ν.data_processing μ hac (R.above i hi d)) _

theorem fixed_depth (hac : ν.Dominated μ) (d : Fin (b+1)) :
    (∑ i ∈ range J, ν.ev (R.readCost ν μ i d)) ≤ ν.kl μ := by
  refine (sum_le_sum (s := range J) fun i hi => R.read_charge ν μ hac (mem_range.mp hi) d).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (ν.cost_nonneg μ hac _)).trans (ν.cost_le μ hac _)

theorem all_depths (hac : ν.Dominated μ) :
    (∑ i ∈ range J, ∑ d, ν.ev (R.readCost ν μ i d)) ≤
      ((b:ℝ)+1) * ν.kl μ := by
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun d _ => R.fixed_depth ν μ hac d
  simpa [sum_const] using h

omit [Fintype H] in
theorem probability_charge (bad : ℕ → Ω → Prop) :
    (∑ i ∈ range J, ∑ d, ν.ev (ν.conditional (R.cut i d)
        (fun x => mark (bad i x)))) =
      ((b:ℝ)+1) * (∑ i ∈ range J, ν.mass (bad i)) := by
  rw [sum_comm]
  simp [Law.ev_conditional, Law.ev_indicator, sum_const]

end ReverseTree

end SpreadProjections
