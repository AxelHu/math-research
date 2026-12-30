module
public import RankTransport.Charge

/-!
# A greedy basis for every prefix of a row order
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {K V R T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrder T] [Fintype R]

def Fresh (K : Type*) [Field K] [Module K V] (v : R → V) (f : R → T) (r : R) :=
  v r ∉ span K (v '' {i | f i < f r})

omit [Fintype R] in
lemma fresh_indep (v : R → V) (f : R → T) (hf : Function.Injective f)
    (S : Finset R) (hS : ∀ i ∈ S, Fresh K v f i) :
    LinearIndepOn K v S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨i,hi,hm⟩ := exists_max_image S f hs
    have ht := ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hS j (mem_erase.mp hj).2)
    have he : (↑S : Set R) = insert i (↑(S.erase i) : Set R) := by
      rw [← coe_insert, insert_erase hi]
    rw [he, linearIndepOn_insert (show i ∉ (↑(S.erase i) : Set R) from notMem_erase _ _)]
    refine ⟨ht,fun h => hS _ hi (span_mono (Set.image_mono ?_) h)⟩
    intro j hj
    have hj' := mem_erase.mp hj
    exact lt_of_le_of_ne (hm _ hj'.2) fun h => hj'.1 (hf h)

omit [Fintype R] in
lemma greedy_span (v : R → V) (f : R → T) (S : Finset R)
    (hS : ∀ j ∈ S, ∀ i, f i < f j → i ∈ S) :
    span K (v '' (S : Set R)) = span K (v '' (↑(S.filter (Fresh K v f)) : Set R)) := by
  classical
  refine le_antisymm ?_ (span_mono (Set.image_mono (filter_subset _ _)))
  let U := span K (v '' (↑(S.filter (Fresh K v f)) : Set R))
  suffices h : ∀ r ∈ S, v r ∈ U by
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  by_contra! h
  obtain ⟨r,hr,hbad⟩ := h
  let B := S.filter (fun i => v i ∉ U)
  obtain ⟨j,hj,hmin⟩ := exists_min_image B f ⟨r,mem_filter.mpr ⟨hr,hbad⟩⟩
  obtain ⟨hjs,hju⟩ := mem_filter.mp hj
  have hjf : ¬Fresh K v f j := fun ha =>
    hju (subset_span ⟨j,mem_filter.mpr ⟨hjs,ha⟩,rfl⟩)
  have hle : span K (v '' {i | f i < f j}) ≤ U := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_contra hh
    exact (not_le_of_gt hi) (hmin i (mem_filter.mpr ⟨hS j hjs i hi,hh⟩))
  exact hju (hle (not_not.mp hjf))

omit [Fintype R] in
lemma greedy_dim (v : R → V) (f : R → T) (hf : Function.Injective f)
    (S : Finset R) (hS : ∀ j ∈ S, ∀ i, f i < f j → i ∈ S) :
    finrank K (span K (v '' (S : Set R))) = (S.filter (Fresh K v f)).card := by
  rw [greedy_span v f S hS, ← Set.range_domRestrict]
  have hin := fresh_indep (K := K) v f hf (S.filter (Fresh K v f))
    (fun _ hi => (mem_filter.mp hi).2)
  let W := S.filter (Fresh K v f)
  have hm : LinearIndependent K (fun r : W => v r.val) := hin
  exact (finrank_span_eq_card hm).trans (Fintype.card_coe W)

end
end PhasePrices.RankTransport
