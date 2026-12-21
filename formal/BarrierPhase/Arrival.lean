import BarrierPhase.TreeLaw
import BarrierPhase.Recursion

/-!
# Reaching a specified generation in the actual random tree

A root and the complete subtree events factor by the product law.
Taking the complement of failure in every active slot gives the
exact recursion, including outcomes with no active slot.
-/

namespace BarrierPhase

open MeasureTheory Set

noncomputable section

namespace Tree

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype ι] {E : ι → Set (Tree Ω ι)}

def branch (u : Ω) (E : ι → Set (Tree Ω ι)) :=
  {t : Tree Ω ι | t [] = u ∧ ∃ i, subtree t i ∈ E i}

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype ι] in
theorem branch_as_diff (u : Ω) (E : ι → Set (Tree Ω ι)) :
    branch u E = block u (fun _ ↦ univ) \ block u (fun i ↦ (E i)ᶜ) := by
  ext t
  simp only [branch,block,mem_setOf_eq,mem_diff,mem_univ,implies_true,
    and_true,mem_compl_iff]
  by_cases h : t [] = u <;> simp [h]

theorem branch_measurable (u : Ω) (h : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (branch u E) := by
  rw [branch_as_diff]
  exact (block_measurable u (fun _ ↦ MeasurableSet.univ)).diff
    (block_measurable u (fun i ↦ (h i).compl))

theorem branch_prob [Fintype Ω] (P : Prob Ω) (u : Ω) (h : ∀ i, MeasurableSet (E i)) :
    (P.tree ι).real (branch u E) =
      P.p u * success (fun i ↦ (P.tree ι).real (E i)) := by
  have sub : block u (fun i ↦ (E i)ᶜ) ⊆ block u (fun _ ↦ univ) :=
    fun t ht ↦ ⟨ht.1, fun _ ↦ mem_univ _⟩
  rw [branch_as_diff,measureReal_diff sub (block_measurable u (fun i ↦ (h i).compl)),
    block_prob P u (fun _ ↦ MeasurableSet.univ),
    block_prob P u (fun i ↦ (h i).compl),success,mul_sub]
  simp [measureReal_compl (h _)]

end Tree

namespace Family

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

def reach (δ : ℝ) : ℕ → ℝ → Set (Tree Ω ι)
  | 0, y => if y ≤ 0 then univ else ∅
  | n+1, y => if y ≤ 0 then ⋃ u, Tree.branch u (fun i ↦
      if F.a u i = 1 then reach δ n (y+F.d u i-δ) else ∅) else ∅

theorem reach_zero (δ y : ℝ) (t : Tree Ω ι) : t ∈ F.reach δ 0 y ↔ y ≤ 0 := by
  rw [reach]
  split <;> simp_all

theorem reach_succ (δ y : ℝ) (t : Tree Ω ι) (n : ℕ) :
    t ∈ F.reach δ (n+1) y ↔ y ≤ 0 ∧ ∃ i, F.a (t []) i = 1 ∧
      subtree t i ∈ F.reach δ n (y+F.d (t []) i-δ) := by
  rw [reach]
  by_cases hy : y ≤ 0
  · simp [hy,Tree.branch]
  · simp [hy]

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem reach_measurable (δ : ℝ) (n : ℕ) (y : ℝ) :
    MeasurableSet (F.reach δ n y) := by
  induction n generalizing y with
  | zero => rw [reach]; split <;> measurability
  | succ n ih =>
    rw [reach]
    split
    · apply MeasurableSet.iUnion
      intro u
      apply Tree.branch_measurable
      intro i
      split
      · exact ih _
      · exact MeasurableSet.empty
    · exact MeasurableSet.empty

theorem reach_prob (δ : ℝ) (n : ℕ) (y : ℝ) :
    (F.P.tree ι).real (F.reach δ n y) = F.val δ n y := by
  induction n generalizing y with
  | zero => rw [reach,val]; split <;> simp
  | succ n ih =>
    rw [reach,val]
    split
    · let E (u : Ω) (i : ι) :=
        if F.a u i = 1 then F.reach δ n (y+F.d u i-δ) else ∅
      have hm (u : Ω) (i : ι) : MeasurableSet (E u i) := by
        unfold E
        split
        · exact F.reach_measurable _ _ _
        · exact MeasurableSet.empty
      have hd : Pairwise (Function.onFun Disjoint (fun u ↦ Tree.branch u (E u))) := by
        intro u v h
        exact disjoint_left.mpr fun _ hu hv ↦ h (hu.1.symm.trans hv.1)
      rw [measureReal_iUnion_fintype hd (fun u ↦ Tree.branch_measurable u (hm u)),next,Prob.avg]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Tree.branch_prob F.P u (hm u)]
      congr 2
      funext i
      unfold E trial
      rcases F.indicator u i with ha|ha <;> simp [ha,ih]
    · simp

end Family

end

end BarrierPhase
