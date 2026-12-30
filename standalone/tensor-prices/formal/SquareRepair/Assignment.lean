module
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Potentials for finite transport

The construction chooses shortest simple walks for the cost
differences. Optimality of the diagonal is used only on cycles.
-/

namespace PhasePrices.SquareRepair

noncomputable section

open Finset

variable {I : Type*}

def walk (c : I → I → ℝ) (i : I) : List I → ℝ
  | [] => 0
  | j :: l => c i j + walk c j l

lemma split_walk (c : I → I → ℝ) (i j : I) (l r : List I) :
    walk c i (l ++ j :: r) = walk c i (l ++ [j]) + walk c j r := by
  induction l generalizing i with
  | nil => simp [walk]
  | cons k l ih => simp [walk, ih k, add_assoc]

variable [Fintype I]

/-- Rotate a simple cycle. The permutation sends each vertex to its
predecessor. The last term also records the predecessor of the initial
vertex when the return edge is redirected to any new target. -/
lemma realize_cycle (c : I → I → ℝ) (hc : ∀ i, c i i = 0)
    (i : I) (l : List I) (h : (i :: l).Nodup) :
    ∃ σ : Equiv.Perm I, (∀ x, x ∉ i :: l → σ x = x) ∧
      ∀ k, walk c i (l ++ [k]) =
        (∑ x, c (σ x) x) - c (σ i) i + c (σ i) k := by
  classical
  induction l generalizing i with
  | nil =>
    refine ⟨Equiv.refl I, fun _ _ => rfl, fun k => ?_⟩
    simp [walk, hc]
  | cons j l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    obtain ⟨σ, hfix, heq⟩ := ih j ht
    have hi : σ i = i := hfix i hn
    have hij : i ≠ j := fun h => hn (by simp [h])
    let τ := (Equiv.swap i j).trans σ
    have hsum : (∑ x, c (τ x) x) =
        (∑ x, c (σ x) x) + c (σ j) i + (c i j - c (σ j) j) := by
      have ht' (x : I) : c (τ x) x = c (σ x) x +
          (if x = i then c (σ j) i else 0) +
          (if x = j then c i j - c (σ j) j else 0) := by
        by_cases hx : x = i
        · subst x
          simp [τ, hij, hi, hc]
        by_cases hy : x = j
        · subst x
          simp [τ, hij.symm, hi]
        simp [τ, Equiv.swap_apply_of_ne_of_ne hx hy, hx, hy]
      simp_rw [ht']
      simp [sum_add_distrib]
    refine ⟨τ, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      exact (congrArg σ (Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1)).trans
        (hfix x (by simpa using hx.2))
    · intro k
      have hti : τ i = σ j := by simp [τ]
      rw [hsum, hti, List.cons_append, walk, heq k]
      ring

/-- Negative cycles would strictly improve the diagonal assignment. -/
lemma cycle_nonneg (c : I → I → ℝ) (hc : ∀ i, c i i = 0)
    (hmin : ∀ σ : Equiv.Perm I, 0 ≤ ∑ x, c (σ x) x)
    (i : I) (l : List I) (h : (i :: l).Nodup) :
    0 ≤ walk c i (l ++ [i]) := by
  obtain ⟨σ, _, hσ⟩ := realize_cycle c hc i l h
  rw [hσ i, sub_add_cancel]
  exact hmin σ

lemma shortest_walk (c : I → I → ℝ) (i : I) :
    ∃ l : List I, (i :: l).Nodup ∧ ∀ r : List I, (i :: r).Nodup →
      walk c i l ≤ walk c i r := by
  classical
  let s := (univ : Finset {l : List I // l.Nodup}).filter (fun l => i ∉ l.val)
  have hs : s.Nonempty := ⟨⟨[], by simp⟩, by simp [s]⟩
  obtain ⟨l, hl, hm⟩ := s.exists_min_image (fun l => walk c i l.val) hs
  refine ⟨l.val, List.nodup_cons.mpr ⟨(mem_filter.mp hl).2, l.property⟩, ?_⟩
  intro r hr
  obtain ⟨hi, hn⟩ := List.nodup_cons.mp hr
  exact hm ⟨r, hn⟩ (by simp [s, hi])

theorem diagonal_potential (c : I → I → ℝ) (hc : ∀ i, c i i = 0)
    (hmin : ∀ σ : Equiv.Perm I, 0 ≤ ∑ x, c (σ x) x) :
    ∃ f : I → ℝ, ∀ i j, f i ≤ c i j + f j := by
  classical
  choose l hn hm using shortest_walk c
  refine ⟨fun i => walk c i (l i), ?_⟩
  intro i j
  change walk c i (l i) ≤ walk c i (j :: l j)
  by_cases hi : i ∈ j :: l j
  · obtain ⟨u, v, huv⟩ := List.mem_iff_append.mp hi
    have hs := hn j
    rw [huv] at hs
    have hsi : (i :: u).Nodup := by
      obtain ⟨hu, _, hd⟩ := List.nodup_append.mp hs
      exact List.nodup_cons.mpr ⟨fun h => hd i h i (by simp) rfl, hu⟩
    rw [huv, split_walk]
    exact le_add_of_nonneg_of_le (cycle_nonneg c hc hmin i u hsi)
      (hm i v hs.of_append_right)
  · exact hm i (j :: l j) (List.nodup_cons.mpr ⟨hi, hn j⟩)

/-- Finite assignment duality with a permutation and potentials attained. -/
theorem assignment (c : I → I → ℝ) :
    ∃ (σ : Equiv.Perm I) (u v : I → ℝ),
      (∀ i j, u i + v j ≤ c i (σ j)) ∧ (∀ i, u i + v i = c i (σ i)) := by
  classical
  obtain ⟨σ, _, hσ⟩ := (univ : Finset (Equiv.Perm I)).exists_min_image
    (fun σ => ∑ i, c i (σ i)) univ_nonempty
  let d i j := c i (σ j) - c j (σ j)
  have hd (i : I) : d i i = 0 := sub_self _
  have hm (τ : Equiv.Perm I) : 0 ≤ ∑ i, d (τ i) i := by
    simp only [d, sum_sub_distrib, sub_nonneg]
    refine (hσ (τ.symm.trans σ) (mem_univ _)).trans_eq ?_
    exact (Fintype.sum_equiv τ _ _ fun i => by simp).symm
  obtain ⟨u, hu⟩ := diagonal_potential d hd hm
  refine ⟨σ, u, fun i => c i (σ i) - u i, ?_, ?_⟩
  · intro i j
    have h : u i ≤ c i (σ j) - c j (σ j) + u j := hu i j
    linarith
  · intro i
    ring

end

end PhasePrices.SquareRepair
