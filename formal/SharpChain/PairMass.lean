import SharpChain.Levels
import SharpChain.Replacement
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Decomposing the ordered incomparable mass and evaluating its diagonal
blocks. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α] {K V S T : Finset α} {w : α → ℝ}

def pairTerm (w : α → ℝ) (x y : α) : ℝ :=
  if ¬ y ≤ x ∧ ¬ x ≤ y then w x * w y else 0

theorem crossMass_eq (S T : Finset α) (w : α → ℝ) :
    crossMass S T w = ∑ x ∈ S, ∑ y ∈ T, pairTerm w x y := by
  simp only [crossMass, Finset.sum_filter, pairTerm]

theorem crossMass_comm (S T : Finset α) (w : α → ℝ) :
    crossMass S T w = crossMass T S w := by
  rw [crossMass_eq, crossMass_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    simp only [pairTerm, and_comm, mul_comm]

theorem crossMass_nonneg (hs : ∀ x ∈ S, 0 ≤ w x) (ht : ∀ x ∈ T, 0 ≤ w x) :
    0 ≤ crossMass S T w := by
  unfold crossMass
  exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
    mul_nonneg (hs x hx) (ht y (Finset.mem_filter.mp hy).1)

theorem crossMass_union (h : Disjoint S T) (V : Finset α) (w : α → ℝ) :
    crossMass (S ∪ T) V w = crossMass S V w + crossMass T V w := by
  unfold crossMass
  exact Finset.sum_union h

theorem LinearSet.zero_cross (hc : LinearSet K) (w : α → ℝ) : crossMass K K w = 0 := by
  rw [crossMass_eq]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  exact if_neg fun h => (hc hx hy).elim h.2 h.1

theorem Heaviest.split_mass (hK : Heaviest K V w) :
    crossMass (K ∪ V) (K ∪ V) w = crossMass V V w + 2 * crossMass V K w := by
  rw [crossMass_union hK.disjoint, crossMass_comm K (K ∪ V), crossMass_union hK.disjoint,
    crossMass_comm V (K ∪ V), crossMass_union hK.disjoint, hK.ordered.zero_cross,
    crossMass_comm K V]
  ring

theorem crossMass_conflict (V K : Finset α) (w : α → ℝ) :
    crossMass V K w = ∑ x ∈ V, w x * chainConflict K w x := by
  simp only [crossMass, chainConflict, Finset.mul_sum]

theorem crossMass_level {r : α → ℕ} (hr : RectRank r)
    (V : Finset α) (w : α → ℝ) (i : ℕ) :
    crossMass (level V r i) (level V r i) w =
      levelMass V r w i ^ 2 - levelSquare V r w i := by
  let T := level V r i
  have atom (x : α) (hx : x ∈ T) :
      ∑ y ∈ T, pairTerm w x y = w x * (∑ y ∈ T, w y) - w x ^ 2 := by
    calc
      ∑ y ∈ T, pairTerm w x y =
          ∑ y ∈ T, (w x * w y - if x = y then w x ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        by_cases h : x = y
        · subst y
          simp [pairTerm, pow_two]
        · have he := (mem_level.mp hx).2.trans (mem_level.mp hy).2.symm
          have h1 := hr.same_rank he h
          have h2 := hr.same_rank he.symm (Ne.symm h)
          simp only [pairTerm, if_pos (And.intro h2 h1), if_neg h, sub_zero]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [hx]
  rw [crossMass_eq]
  change (∑ x ∈ T, ∑ y ∈ T, pairTerm w x y) = _
  rw [Finset.sum_congr rfl atom, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [levelMass, levelSquare, T, pow_two]

end SharpChain
