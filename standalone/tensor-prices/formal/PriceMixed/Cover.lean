module
public import PriceMixed.Selected

@[expose] public section

/-!
# Charging a finite cover of tested rows

Each witness is one choice of a final test and two directions in that
test space. The index set can repeat tests, so the cost is a finite
constant independent of the number of slots.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Module Submodule
open scoped BigOperators

variable {I J L T K : Type*} [Field K] [Fintype I] [Fintype L]

theorem finrank_sup_sum (A : T → Submodule K (I → K)) (s : Finset T) :
    finrank K ↥(s.sup A) ≤ ∑ t ∈ s, finrank K (A t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sup_insert, sum_insert ht]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

/-- Set just the indicated rows of P to zero. -/
def clear [DecidableEq L] (P : Matrix L I K) (R : Finset L) : Matrix L I K :=
  Matrix.of fun j i => if j ∈ R then 0 else P j i

variable [Fintype T] [DecidableEq L]

theorem rank_clear_le (P : Matrix L I K) (R : Finset L) (S : T → Finset L)
    (h : ∀ j ∈ R, ∃ t, j ∈ S t) :
    (P - clear P R).rank ≤ ∑ t, (P.submatrix (fun j : S t => j.val) id).rank := by
  let A := fun t => P.submatrix (fun j : S t => j.val) id
  let U := fun t => span K (Set.range (A t).row)
  have he : span K (Set.range (P - clear P R).row) ≤ univ.sup U := by
    apply span_le.mpr
    rintro x ⟨j, rfl⟩
    by_cases hj : j ∈ R
    · obtain ⟨t, ht⟩ := h j hj
      have hs : U t ≤ univ.sup U := Finset.le_sup (f := U) (mem_univ t)
      apply hs
      apply subset_span
      refine ⟨⟨j, ht⟩, ?_⟩
      ext i
      simp [clear, A, hj]
    · have hz : (P - clear P R).row j = 0 := by
        ext i
        simp [clear, hj]
      rw [hz]
      exact zero_mem _
  have hi := (Submodule.finrank_mono he).trans (finrank_sup_sum U univ)
  simpa only [U, A, Matrix.finrank_span_range_row] using hi

variable [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype K]
  {W : T → Type*} [∀ t, AddCommGroup (W t)] [∀ t, Module K (W t)] [∀ t, Fintype (W t)]

/-- Whenever every selected row is detected by some tested polar entry,
clearing all those rows costs O(l) rank. The tests can have different
depths, directions, and one-block factors. -/
theorem clear_charge {χ : K → ℂ} (hχ : Character χ)
    (P : Matrix L I K) (N : Matrix L J K) (hn : Function.Bijective N.mulVec)
    {Q : (t : T) → L → W t → K}
    {H : (t : T) → L → W t →ₗ[K] (W t →ₗ[K] K)}
    (h : ∀ t j, Polar (Q t j) (H t j))
    (d : (t : T) → L → W t)
    {f : (t : T) → (I → W t) → ℂ} {g : (t : T) → (J → W t) → ℂ}
    (hf : ∀ t, Disk (f t)) (hg : ∀ t, Disk (g t)) (a : T → ℕ) (l : ℝ)
    (hm : ∀ t, Real.exp (-(2 ^ a t * l)) ≤
      ‖𝔼 z, block P N χ (Q t) (d t) (f t) (g t) z‖)
    (r s : (t : T) → W t) (R : Finset L)
    (hr : ∀ j ∈ R, ∃ t, H t j (r t) (s t) ≠ 0) :
    ((P - clear P R).rank : ℝ) * Real.log (Fintype.card K) ≤
      (∑ t, 2 * (2 : ℝ) ^ a t) * l := by
  classical
  let S := fun t => univ.filter (fun j => H t j (r t) (s t) ≠ 0)
  have hc : ∀ j ∈ R, ∃ t, j ∈ S t := by
    intro j hj
    obtain ⟨t, ht⟩ := hr j hj
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  have hl : 0 ≤ Real.log (Fintype.card K) :=
    Real.log_nonneg (by exact_mod_cast Fintype.one_lt_card.le)
  have he := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (rank_clear_le P R S hc)) hl
  rw [Nat.cast_sum, sum_mul] at he
  rw [sum_mul]
  refine he.trans (sum_le_sum fun t _ => ?_)
  exact selected_charge hχ P N hn (h t) (d t) (hf t) (hg t) (hm t)
    (r t) (s t) (S t) (fun _ hj => (mem_filter.mp hj).2)

end
end PhasePrices.Mixed
