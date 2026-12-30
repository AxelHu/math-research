module
public import RankTransport.Profile

/-!
# Matching every prescribed subset of rows to heavy columns

The chosen columns may depend on the subset. The lower bounds on
their masses are simultaneous and fixed by the rank profile.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {K R C : Type*} [Field K] [Fintype R] [Fintype C]

def colVec (A : Matrix R C K) (S : Finset R) (c : C) : S → K :=
  fun r => A r.val c

lemma prefix_rank (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ)
    (S T : Finset R) (hT : T ⊆ S)
    (t : ℝ) (ht : 0 < t) (hv : ∀ r ∈ T, t ≤ strength A b s r) :
    T.card ≤ (rectangle A S (heavy s t)).rank := by
  have hi := fresh_indep (K := K) (rowVec A (heavy s t)) (priority b) (priority_inj b) T
    (fun r hr => (strength_iff A b s r t ht).mp (hv r hr))
  have hdim : (rectangle A T (heavy s t)).rank = T.card := by
    rw [← Matrix.finrank_span_range_row]
    have hl : LinearIndependent K (fun r : T => rowVec A (heavy s t) r.val) := hi
    exact (finrank_span_eq_card hl).trans (Fintype.card_coe T)
  rw [← hdim]
  let f (r : T) : S := ⟨r.val,hT r.property⟩
  have hx : rectangle A T (heavy s t) = (rectangle A S (heavy s t)).submatrix f
      (id : heavy s t → heavy s t) := rfl
  rw [hx]
  exact (rectangle A S (heavy s t)).rank_submatrix_le f id

lemma extend_column (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ)
    (S T : Finset R) (hT : T ⊆ S)
    (t : ℝ) (ht : 0 < t) (hv : ∀ r ∈ T, t ≤ strength A b s r)
    (U : Finset R) (hlt : U.card < T.card) (g : R → C) :
    ∃ c, t ≤ s c ∧ colVec A S c ∉ span K ((colVec A S ∘ g) '' (U : Set R)) := by
  by_contra! h
  let W := span K ((colVec A S ∘ g) '' (U : Set R))
  have hW : finrank K W ≤ U.card := by
    unfold W; rw [← Set.range_domRestrict]
    exact (finrank_range_le_card (R := K) (fun i : U => colVec A S (g i.val))).trans_eq
      (Fintype.card_coe U)
  have hle : span K (Set.range (rectangle A S (heavy s t)).col) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact h c.val (mem_filter.mp c.property).2
  have hdim := Submodule.finrank_mono hle
  rw [Matrix.finrank_span_range_col] at hdim
  exact (not_le_of_gt hlt) ((prefix_rank A b s S T hT t ht hv).trans (hdim.trans hW))

lemma match_partial [Nonempty C] (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ)
    (S : Finset R) (hp : ∀ r ∈ S, 0 < strength A b s r)
    (T : Finset R) (hT : T ⊆ S) :
    ∃ g : R → C, (∀ i ∈ T, strength A b s i ≤ s (g i)) ∧
        LinearIndepOn K (colVec A S ∘ g) T := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|hn
    · subst T; exact ⟨fun _ => Classical.arbitrary C, by simp, by simp⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image T (strength A b s) hn
    obtain ⟨g,hg,hgi⟩ := ih (T.erase i) (erase_ssubset hi)
      ((erase_subset _ _).trans hT)
    obtain ⟨c,hc,he⟩ := extend_column A b s S T hT _ (hp i (hT hi)) hm
      (T.erase i) (card_erase_lt_of_mem hi) g
    let f := Function.update g i c
    have hf : Set.EqOn (colVec A S ∘ g) (colVec A S ∘ f) (T.erase i) := by
      intro j hj
      simp [Function.comp, f, Function.update_of_ne (mem_erase.mp hj).1]
    refine ⟨f,?_,?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j; simpa [f] using hc
      simpa [f, Function.update_of_ne h] using hg j (mem_erase.mpr ⟨h,hj⟩)
    have ht : (↑T : Set R) = insert i (↑(T.erase i) : Set R) := by
      rw [← coe_insert, insert_erase hi]
    rw [ht, linearIndepOn_insert (show i ∉ (↑(T.erase i) : Set R) from notMem_erase _ _)]
    refine ⟨hgi.congr hf, ?_⟩
    rw [← hf.image_eq]
    simpa [f] using he

/-- Every subset simultaneously admits columns of at least the prescribed
strengths whose restrictions to precisely these rows are independent. -/
theorem match_subset (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ)
    (S : Finset R) (hp : ∀ r ∈ S, 0 < strength A b s r) :
    ∃ g : S → C, (∀ i, strength A b s i.val ≤ s (g i)) ∧
        LinearIndependent K (fun i => colVec A S (g i)) := by
  rcases S.eq_empty_or_nonempty with he|hn
  · subst S
    let g : (∅ : Finset R) → C := fun x => False.elim (notMem_empty _ x.property)
    exact ⟨g, fun x => False.elim (notMem_empty _ x.property),
      linearIndependent_empty_type⟩
  obtain ⟨r,hr⟩ := hn
  have hc : 0 < (rectangle A S (heavy s (strength A b s r))).rank :=
    lt_of_lt_of_le (by simp : 0 < ({r} : Finset R).card)
      (prefix_rank A b s S {r} (singleton_subset_iff.mpr hr) _ (hp r hr) (by simp))
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hc (Matrix.rank_le_card_width _))
  have : Nonempty C := ⟨c.val⟩
  obtain ⟨g,hg,hi⟩ := match_partial A b s S hp S Subset.rfl
  exact ⟨fun i => g i.val,fun i => hg i.val i.property,hi⟩

end
end PhasePrices.RankTransport
