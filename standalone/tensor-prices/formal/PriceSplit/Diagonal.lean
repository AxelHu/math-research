module
public import PriceSplit.Minor

/-!
# Low rank on disjoint rectangles forces a diagonal approximation
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Select a largest nonsingular minor with disjoint row and column sets. -/
theorem exists_max_disjoint (A : Matrix ι ι K) :
    ∃ R I, Disjoint R I ∧ Minor A R I ∧
      ∀ R' I', Disjoint R' I' → Minor A R' I' → #R' ≤ #R := by
  classical
  let S : Finset (Finset ι) := univ.filter fun R => ∃ I, Disjoint R I ∧ Minor A R I
  have h : S.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, ∅, disjoint_empty_left _, minor_empty A⟩⟩
  obtain ⟨R, hR, hmax⟩ := S.exists_max_image card h
  obtain ⟨I, hd, hm⟩ := (mem_filter.mp hR).2
  exact ⟨R, I, hd, hm, fun R' I' hd' hm' =>
    hmax R' (mem_filter.mpr ⟨mem_univ _, I', hd', hm'⟩)⟩

/-- A Schur complement proof. The three error spaces are the pivot rows,
the rows indexed by the pivot columns, and the coordinate rows indexed
by the pivot rows. -/
theorem diagonal_of_disjoint_minors [DecidableEq ι] (A : Matrix ι ι K) (r : ℕ)
    (h : ∀ R I, Disjoint R I → Minor A R I → #R ≤ r) :
    ∃ d : ι → K, (A - Matrix.diagonal d).rank ≤ 3 * r := by
  obtain ⟨R, I, hd, hm, hmax⟩ := exists_max_disjoint A
  have hr := h R I hd hm
  have hc := hm.1
  have key : ∀ j : ι, ∃ t : K, ∃ x ∈ rows A R ⊔ rows A I,
      ∀ k ∉ R, (A j k - (if j = k then t else 0)) = x k := by
    intro j
    by_cases hj : j ∈ R
    · exact ⟨0, A j, mem_sup_left (row_mem A hj), fun k _ => by simp⟩
    by_cases hj' : j ∈ I
    · exact ⟨0, A j, mem_sup_right (row_mem A hj'), fun k _ => by simp⟩
    obtain ⟨x, hx, hI⟩ := hm.cancel j
    refine ⟨A j j - x j, x, mem_sup_left hx, fun k hk => ?_⟩
    by_cases hjk : j = k
    · subst k
      simp
    rw [ite_eq_right hjk, sub_zero]
    by_contra hneq
    have hd' : Disjoint (insert j R) (insert k I) :=
      disjoint_insert_left.mpr ⟨by simp [hjk, hj'], disjoint_insert_right.mpr ⟨hk, hd⟩⟩
    have he := hmax _ _ hd' (hm.grow hj hx hI hneq)
    rw [card_insert_of_notMem hj] at he
    omega
  choose d x hx hdx using key
  let U := rows A R ⊔ rows A I
  have hb : finrank K ↥(U ⊔ onColumns K R) ≤ 3 * r := by
    have h₁ := (finrank_add_le_finrank_add_finrank (rows A R) (rows A I)).trans
      (Nat.add_le_add (rows_dim_le A R) (rows_dim_le A I))
    exact (finrank_add_le_finrank_add_finrank _ _).trans
      ((Nat.add_le_add h₁ (onColumns_dim_le K R)).trans (by omega))
  refine ⟨d, ?_⟩
  rw [← Matrix.finrank_span_range_row]
  apply le_trans _ hb
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine mem_sup.mpr ⟨x j, hx j, _, ?_, add_sub_cancel _ _⟩
  intro k hk
  change (A - Matrix.diagonal d) j k - x j k = 0
  rw [sub_eq_zero, Matrix.sub_apply, Matrix.diagonal_apply]
  exact hdx j k hk

/-- If all disjoint rectangles have rank at most r, changing the matrix
by rank at most 3r makes it diagonal. -/
theorem diagonal_of_rectangles [DecidableEq ι] (A : Matrix ι ι K) (r : ℕ)
    (h : ∀ R I : Finset ι, Disjoint R I →
      (A.submatrix (fun j : R => j.val) (fun k : I => k.val)).rank ≤ r) :
    ∃ d : ι → K, (A - Matrix.diagonal d).rank ≤ 3 * r := by
  refine diagonal_of_disjoint_minors A r fun R I hd hm => ?_
  rw [hm.1, ← hm.2]
  exact h R I hd

end PhasePrices.Split
