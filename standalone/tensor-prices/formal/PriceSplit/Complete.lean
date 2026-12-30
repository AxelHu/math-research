module
public import PriceSplit.Minor

/-!
# Completing an independent list without additional rank loss

The desired rows of a partially specified invertible matrix are already
independent. Their changes belong to a subspace U. We keep this very
same subspace when extending the replacement to the rest of the rows.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K ι α β : Type*} [Field K]

/-- Restrict to the chosen row set, keeping all columns. -/
def onRows (A : Matrix α β K) (J : Finset α) : Matrix J β K :=
  A.submatrix Subtype.val id

theorem onRows_independent {A : Matrix α β K} (ha : LinearIndependent K A.row)
    (J : Finset α) : LinearIndependent K (onRows A J).row :=
  ha.comp _ Subtype.val_injective

theorem rows_dim {A : Matrix α β K} (ha : LinearIndependent K A.row)
    (J : Finset α) : finrank K (rows A J) = #J :=
  (finrank_span_eq_card (onRows_independent ha J)).trans (Fintype.card_coe J)

/-- One step of the extension. No affine translate A j + U for a new row
can lie inside the target row span. Otherwise the span contains the
old rows and also A j, exceeding its dimension. -/
private theorem choose_new [Fintype β] {A B : Matrix α β K}
    (ha : LinearIndependent K A.row) (U : Submodule K (β → K)) (R : Finset α)
    (hr : ∀ i ∈ R, A i - B i ∈ U) {j : α} (hj : j ∉ R) :
    ∃ b ∉ rows B R, A j - b ∈ U := by
  classical
  by_contra! h
  have hall : ∀ b, A j - b ∈ U → b ∈ rows B R := by
    intro b hb
    exact by_contra fun hn => h b hn hb
  have hjm : A j ∈ rows B R := hall _ (by simp)
  have hu : U ≤ rows B R := by
    intro x hx
    have hm := hall (A j - x) (by simpa using hx)
    simpa using (rows B R).sub_mem hjm hm
  have hsub : rows A (insert j R) ≤ rows B R := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    rcases mem_insert.mp i.property with hi | hi
    · change A i.val ∈ rows B R
      rw [hi]
      exact hjm
    · have hm := (rows B R).add_mem (hu (hr i hi)) (row_mem B hi)
      simpa using hm
  have hcard := (Submodule.finrank_mono hsub).trans (rows_dim_le B R)
  rw [rows_dim ha, card_insert_of_notMem hj] at hcard
  omega

private theorem rows_univ_rank [Fintype α] [Fintype β] (A : Matrix α β K) :
    finrank K (rows A univ) = A.rank := by
  have h : rows A univ = span K (Set.range A.row) := by
    exact le_antisymm
      (span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact subset_span ⟨i.val, rfl⟩))
      (span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact row_mem A (mem_univ i)))
  rw [h, Matrix.finrank_span_range_row]

/-- Extending a prescription on a row set preserves its exact rank cost. -/
theorem complete_rows [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (ha : IsUnit A) (J : Finset ι) (B : Matrix J ι K)
    (hb : LinearIndependent K B.row) :
    ∃ C : Matrix ι ι K, IsUnit C ∧ onRows C J = B ∧
      (A - C).rank ≤ (onRows A J - B).rank := by
  classical
  let U := span K (Set.range (onRows A J - B).row)
  let P (R : Finset ι) := J ⊆ R ∧ ∃ C : Matrix ι ι K, onRows C J = B ∧
    (∀ i ∈ R, A i - C i ∈ U) ∧ finrank K (rows C R) = #R
  have he : P J := by
    let C := Matrix.of fun i : ι => if hi : i ∈ J then B ⟨i, hi⟩ else A i
    have hc : onRows C J = B := by
      ext i k
      simp [onRows, C, i.property]
    have hd : finrank K (rows C J) = (onRows C J).rank :=
      Matrix.finrank_span_range_row _
    refine ⟨Subset.rfl, C, hc, fun i hi => ?_, ?_⟩
    · refine subset_span ⟨⟨i, hi⟩, ?_⟩
      change A i - B ⟨i, hi⟩ = A i - C i
      ext k
      simp [C, hi]
    · rw [hd, hc, hb.rank_matrix, Fintype.card_coe]
  obtain ⟨R, hR, hmax⟩ := (univ.filter P).exists_max_image card
    ⟨J, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨hJR, C, hc, hU, hd⟩ := (mem_filter.mp hR).2
  have hall : R = univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    by_contra hj
    obtain ⟨b, hnew, hbU⟩ := choose_new
      (Matrix.linearIndependent_rows_of_isUnit ha) U R hU hj
    let T := Matrix.of fun i : ι => if i = j then b else C i
    have ht : ∀ i ∈ R, T i = C i := by
      intro i hi
      have hn : i ≠ j := fun e => hj (e ▸ hi)
      ext k
      simp [T, hn]
    have hn : T j = b := by ext k; simp [T]
    have hsub : rows C R ⊔ K ∙ b ≤ rows T (insert j R) := by
      refine sup_le (span_le.mpr ?_) ((span_singleton_le_iff_mem ..).mpr ?_)
      · rintro _ ⟨i, rfl⟩
        change C i.val ∈ rows T (insert j R)
        rw [← ht i i.property]
        exact row_mem T (mem_insert_of_mem i.property)
      · rw [← hn]
        exact row_mem T (mem_insert_self _ _)
    have hP : P (insert j R) := by
      refine ⟨hJR.trans (subset_insert j R), T, ?_, ?_, ?_⟩
      · rw [← hc]
        ext i k
        exact congrFun (ht i (hJR i.property)) k
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [hn]
          exact hbU
        · rw [ht i hi]
          exact hU i hi
      · refine le_antisymm (rows_dim_le T _) ?_
        have hh := Submodule.finrank_mono hsub
        rw [finrank_sup_span_singleton hnew, hd] at hh
        rw [card_insert_of_notMem hj]
        exact hh
    have hf := hmax _ (mem_filter.mpr ⟨mem_univ _, hP⟩)
    rw [card_insert_of_notMem hj] at hf
    omega
  subst R
  rw [rows_univ_rank, card_univ] at hd
  have hu : IsUnit C := Matrix.vecMul_surjective_iff_isUnit.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hd)
  refine ⟨C, hu, hc, ?_⟩
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hU i (mem_univ _)

end PhasePrices.Split
