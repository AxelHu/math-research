module
public import PriceSplit.Pivot
public import PriceSplit.Matching

/-!
# Two disjoint column bases, including the repairs at cost 3r

Let U be the span of the r pivot rows and the r coordinate rows of the
first basis. Every row outside U is a nonzero coordinate row modulo U.
Match the r pivot rows to the r basis coordinates. The remaining matches
cover all the rows modulo U, so at most dim(U) - r rows remain to repair.
The repair cost and dim(U) sum to at most 3r.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq β]

/-- A reserved set of r coordinate rows in the error space pairs
with r prescribed rows there. Only the remaining labels are needed
to span the source modulo that space. -/
theorem monomial_of_reserved (A : Matrix α β K)
    (ha : LinearIndependent K A.row) (R : Finset α) (I : Finset β)
    (hcard : #R = #I) (U : Submodule K (β → K))
    (hr : rows A R ≤ U) (hi : onColumns K I ≤ U)
    (h : ∀ j, A j ∉ U → ∃ k ∉ I, ∃ c : K, c ≠ 0 ∧ A j - Pi.single k c ∈ U) :
    ∃ (f : α ↪ β) (c : α → K), (∀ j, c j ≠ 0) ∧
      (A - monomial f c).rank + #R ≤ 2 * finrank K U := by
  classical
  let P (j : α) (k : β) := (j ∈ R ↔ k ∈ I) ∧ ∃ c, c ≠ 0 ∧ A j - Pi.single k c ∈ U
  obtain ⟨f, G, hg, hcover⟩ := cover_columns (ha.rank_matrix.symm.le.trans A.rank_le_card_width) P
  have hrg : R ⊆ G := by
    intro j hj
    by_contra hjg
    have hsub : I ⊆ (G ∩ R).image f := by
      intro k hk
      have ha' : P j k := by
        refine ⟨iff_of_true hj hk, 1, one_ne_zero, U.sub_mem (hr (row_mem A hj)) (hi ?_)⟩
        intro l hl
        exact Pi.single_eq_of_ne (fun he : l = k => hl (he.symm ▸ hk)) _
      obtain ⟨i, hiG, hiK⟩ := mem_image.mp (hcover j k hjg ha')
      exact mem_image.mpr ⟨i, mem_inter.mpr ⟨hiG, (hg i hiG).1.mpr (hiK.symm ▸ hk)⟩, hiK⟩
    have he : G ∩ R = R := eq_of_subset_of_card_le inter_subset_right
      (hcard.le.trans ((card_le_card hsub).trans card_image_le))
    exact hjg (inter_eq_right.mp he hj)
  have he : ∀ j, ∃ c : K, c ≠ 0 ∧ (j ∈ G → A j - Pi.single (f j) c ∈ U) := by
    intro j
    by_cases hj : j ∈ G
    · obtain ⟨c, hc, hx⟩ := (hg j hj).2
      exact ⟨c, hc, fun _ => hx⟩
    · exact ⟨1, one_ne_zero, fun he => (hj he).elim⟩
  choose c hc hgood using he
  let W := (G \ R).image f
  have hrow : span K (Set.range A.row) ≤ U ⊔ onColumns K W := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : A j ∈ U
    · exact mem_sup_left hj
    have hjr : j ∉ R := fun h' => hj (hr (row_mem A h'))
    have exists_match : ∃ k ∈ W, ∃ t : K, A j - Pi.single k t ∈ U := by
      by_cases hj' : j ∈ G
      · exact ⟨f j, mem_image_of_mem _ (mem_sdiff.mpr ⟨hj', hjr⟩), c j, hgood j hj'⟩
      obtain ⟨k, hk, t, ht, hkt⟩ := h j hj
      obtain ⟨i, hiG, heq⟩ := mem_image.mp (hcover j k hj' ⟨iff_of_false hjr hk, t, ht, hkt⟩)
      have hir : i ∉ R := fun h' => hk (heq ▸ (hg i hiG).1.mp h')
      exact ⟨k, mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hiG, hir⟩, heq⟩, t, hkt⟩
    obtain ⟨k, hk, t, hkt⟩ := exists_match
    refine mem_sup.mpr ⟨_, hkt, Pi.single k t, ?_, sub_add_cancel _ _⟩
    intro l hl
    exact Pi.single_eq_of_ne (fun e : l = k => hl (e.symm ▸ hk)) _
  have hbad : #(univ \ G) + #R ≤ finrank K U := by
    have hdim := (Submodule.finrank_mono hrow).trans
      ((finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add_left (onColumns_dim_le K W) _))
    dsimp only [W] at hdim
    rw [finrank_span_eq_card ha, card_image_of_injective _ f.injective] at hdim
    have h₁ := card_sdiff_add_card_eq_card hrg
    have h₂ := card_sdiff_add_card_eq_card (subset_univ G)
    rw [card_univ] at h₂
    omega
  let B := A - monomial f c
  have hfinal : span K (Set.range B.row) ≤ U ⊔ rows B (univ \ G) := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ G
    · exact mem_sup_left (hgood j hj)
    · exact mem_sup_right (row_mem B (mem_sdiff.mpr ⟨mem_univ _, hj⟩))
  have hdim := (Submodule.finrank_mono hfinal).trans
    ((finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left (rows_dim_le B _) _))
  rw [Matrix.finrank_span_range_row] at hdim
  refine ⟨f, c, hc, ?_⟩
  change B.rank + #R ≤ _
  omega

/-- Main row estimate with the cost of making every row nonzero
and all occupied columns distinct included in the constant 3. -/
theorem two_bases (A : Matrix α β K) (ha : LinearIndependent K A.row) (r : ℕ)
    (bound : ∀ R I I', Double A R I I' → #R ≤ r) :
    ∃ (f : α ↪ β) (c : α → K), (∀ j, c j ≠ 0) ∧ (A - monomial f c).rank ≤ 3 * r := by
  obtain ⟨R, I, I', h, hmax⟩ := exists_max_double A
  obtain ⟨f, c, hc, he⟩ := monomial_of_reserved A ha R I h.2.1.1
    (rows A R ⊔ onColumns K I) le_sup_left le_sup_right (h.reserved ha hmax)
  have hd := (finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add (rows_dim_le A R) (onColumns_dim_le K I))
  have hr := bound _ _ _ h
  have hi := h.2.1.1
  exact ⟨f, c, hc, by omega⟩

end PhasePrices.Split
