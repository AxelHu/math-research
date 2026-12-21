import PhaseDetection.RefinementBasic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Transferring a saturated wiring between characteristics

A nonconstant solution which uses the same list of words on both sides
forces a purely combinatorial identity on the permutations. This is the
exclusion used after reduction to characteristic nineteen.
-/

namespace HighDegree.Balance

open Finset
open PhaseDetection.Refinement

section Transfer

variable {I J V K : Type*} [Fintype J] [DecidableEq I] [DecidableEq K]

theorem involutions_of_self_match (L : J → V → K) (π : J → Equiv.Perm I)
    (X : I → V) (e : ℕ) (pos : 0 < e)
    (small : ∀ x y : V, x ≠ y → #{t | L t x = L t y} ≤ e)
    (uniform : ∀ i j, #{t | π t i = j} = e)
    (match_eq : ∀ t i, L t (X (π t i)) = L t (X i))
    (nonconstant : ∃ i j, X i ≠ X j) :
    ∀ t, Function.Involutive (π t) := by
  have meet : ∀ i j, X i ≠ X j → ∀ t, π t i = j ↔ L t (X i) = L t (X j) := by
    intro i j hij t
    have eq : ({u | π u i = j} : Finset J) = ({u | L u (X i) = L u (X j)} : Finset J) := by
      apply eq_of_subset_of_card_le
      · intro u hu
        have h := (mem_filter.mp hu).2
        exact mem_filter.mpr ⟨mem_univ _, by rw [← h, match_eq]⟩
      · rw [uniform i j]
        exact small _ _ hij
    have := congrArg (fun s : Finset J => t ∈ s) eq
    simpa using this
  obtain ⟨a,b,hab⟩ := nonconstant
  have inj : Function.Injective X := by
    intro i j h
    have hex : ∃ k, X k ≠ X i := by
      by_cases ha : X a = X i
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    obtain ⟨k, hk⟩ := hex
    have hp : 0 < #{t | π t k = i} := by rw [uniform]; exact pos
    obtain ⟨t, ht⟩ := card_pos.mp hp
    have hi := (mem_filter.mp ht).2
    have heq := (meet _ _ hk t).mp hi
    rw [h] at heq hk
    exact hi.symm.trans ((meet _ _ hk t).mpr heq)
  intro t i
  by_cases h : π t i = i
  · rw [h, h]
  · exact (meet _ _ (fun heq => h (inj heq)) t).mpr (match_eq t i)

end Transfer

section Swap

variable {I V K : Type*} [Fintype I] [Field K] [AddCommGroup V] [Module K V]

/-- Once centered solutions lie on a line, swapping the two tables can
act on this line only by a scalar. Such a swap kills the discrepancy. -/
theorem scalar_swap_defect (Q : QuadraticForm K V) (X Y : I → V) (c : K)
    (h : ∀ i, c • X i = Y i) (g : ∀ i, c • Y i = X i) :
    defect Q X Y = 0 := by
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro i _
  by_cases z : X i = 0
  · rw [← h, z, smul_zero]
  have sq : c*c = 1 := by
    apply smul_left_injective K z
    change (c*c) • X i = (1 : K) • X i
    rw [mul_smul, h, g, one_smul]
  rw [← h, Q.map_smul, sq, one_smul]

end Swap

end HighDegree.Balance
