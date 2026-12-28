import Permission
import Mathlib.Tactic.Linarith

/-!
# The sharp charge for m authorized deletable labels

If there is more than one mark, their private deletions are distinct
singletons. Sum the basis sizes after subtracting the common set of
witness labels from the enlarged bases. A face saves at least one label.
-/
noncomputable section
namespace ToleranceBundle.Permission
open Finset ToleranceClocks ToleranceTrees TolerancePairs
open scoped Classical

variable {V : Type} [DecidableEq V] {c : Clock V} {I : Finset ℕ}
    {S D : Finset V} {d n : ℕ} {K : Family V}

omit [DecidableEq V] in
/-- Every singleton witness occurs in every other basis. -/
lemma contained {A : ℕ → Finset V} (hw : ∀ i ∈ I, Witness 1 I c.lo i (A i))
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : A i ⊆ c.lo j := by
  obtain ⟨u,hu,ha⟩ := (hw _ hi).2.2 _ hj hne.symm
  intro v hv
  exact (card_le_one.mp (hw _ hi).1 v hv u ha).symm ▸ hu

lemma union_size {A : ℕ → Finset V} (hw : ∀ i ∈ I, Witness 1 I c.lo i (A i))
    (hr : 1 < #I) : #(I.biUnion A) = #I := by
  have hp : (I : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun _ h1 h2 =>
      disjoint_left.mp (hw _ hj).2.1 h2 (contained hw hi hj hne h1)
  rw [card_biUnion hp]
  have h1 (i) (hi : i ∈ I) : #(A i) = 1 := by
    obtain ⟨j,hj,hne⟩ := exists_mem_ne hr i
    obtain ⟨u,_,hu⟩ := (hw _ hi).2.2 _ hj hne
    exact le_antisymm (hw _ hi).1 (card_pos.mpr ⟨u,hu⟩)
  rw [sum_const_nat h1, mul_one]

variable [Fintype V]

theorem Final.price (h : Final c D S I) (hc : Fits c K d) (hd : 1 ≤ #D)
    (hm : ∀ r : ℕ, 1 ≤ r → r ≤ #D → r*(d+3) ≤ n+1+r*r) :
    #(paid c S I) ≤ n+1 ∧ (S ∈ allow D K → #(paid c S I) ≤ n) := by
  have hp : ∀ i ∈ I, ∃ A ⊆ D, Witness 1 I c.lo i A ∧ c.score (S \ A) = i := h.1
  choose! A ha hw he using hp
  let U := I.biUnion A
  have hi : 1 ≤ #I := by
    obtain ⟨i,hi,_⟩ := h.misses (empty_subset _) (by simp)
    exact card_pos.mpr ⟨i,hi⟩
  have hu : U ⊆ D := biUnion_subset.mpr ha
  have hmul : #I ≤ #D ∧ #U + #I * #I ≤ #I * #U + #I := by
    rcases lt_or_eq_of_le hi with hr|hr
    · have eq : #U = #I := union_size hw hr
      exact ⟨eq ▸ card_le_card hu,by rw [eq, add_comm]⟩
    rw [← hr,one_mul,one_mul]
    exact ⟨hd,by omega⟩
  let B (i) := c.lo i \ U
  have hpaid : paid c S I ⊆ U ∪ I.biUnion B := by
    intro x hx
    by_cases hx' : x ∈ U
    · exact mem_union_left _ hx'
    apply mem_union_right
    rcases mem_union.mp hx with h1|h2
    · obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h1
      exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hb,hx'⟩⟩
    obtain ⟨hs,hn⟩ := mem_sdiff.mp h2
    exfalso
    apply hn
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => (c.locate (he i hi)).2 ?_⟩
    exact mem_sdiff.mpr ⟨hs,fun e => hx' (mem_biUnion.mpr ⟨i,hi,e⟩)⟩
  have h1 (i) (hi : i ∈ I) : #(B i) + #U ≤ #(c.lo i) + 1 := by
    have hs : U ⊆ c.lo i ∪ A i := by
      intro x hx
      obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hx
      by_cases e : j = i
      · subst j
        exact mem_union_right _ ha
      exact mem_union_left _ (contained hw hj hi e ha)
    have hl : B i ⊆ (c.lo i ∪ A i) \ U := sdiff_subset_sdiff subset_union_left Subset.rfl
    have hdiff := card_le_card hl
    rw [card_sdiff_of_subset hs] at hdiff
    have hcard := card_le_card hs
    have hplus := card_union_le (c.lo i) (A i)
    have hsize := (hw i hi).1
    omega
  have h2 (i) (hi : i ∈ I) : #(B i) + #U ≤ d+2 := by
    have he := hc.cost (c.lo i)
    rw [h.1.list.rate hi] at he
    exact (h1 i hi).trans (Nat.add_le_add_right he 1)
  have h3 : #(paid c S I) + #I * #I ≤ (∑ i ∈ I, (#(B i) + #U)) + #I := by
    rw [sum_add_distrib, sum_const_nat (s:=I) (f:=fun _ => #U) (m:=#U) (fun _ _ => rfl)]
    have h0 := (card_le_card hpaid).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le (s:=I) (t:=B)) #U))
    omega
  have h4 := hm #I hi hmul.1
  rw [show d+3 = d+2+1 by omega, Nat.mul_succ] at h4
  constructor
  · have ht := sum_le_sum h2
    rw [sum_const_nat (s:=I) (f:=fun _ => d+2) (m:=d+2) (fun _ _ => rfl)] at ht
    omega
  intro hs
  obtain ⟨i,hi,hk⟩ := (h.faces hc).mp hs
  have he := hc.cheap _ hk
  rw [h.1.list.rate hi] at he
  have ht := sum_lt_sum h2 ⟨i,hi,by have := h1 i hi; omega⟩
  rw [sum_const_nat (s:=I) (f:=fun _ => d+2) (m:=d+2) (fun _ _ => rfl)] at ht
  omega

theorem restricted (h : Presented K d) (hd : 1 ≤ #D)
    (hm : ∀ r : ℕ, 1 ≤ r → r ≤ #D → r*(d+3) ≤ n+1+r*r) :
    Presented (allow D K) n := by
  obtain ⟨c,hc⟩ := h
  apply build (allow_closed hc.closed) (ticket c D) (tickets_monotone c D)
  · intro S hs T e
    rwa [(winner c D T).faces hc,((ticket_eq c D T S).mp e).1,← (winner c D S).faces hc]
  intro S
  obtain ⟨hu,hl⟩ := (winner c D S).price hc hd hm
  exact ⟨_,_,interval c D S,hl,hu⟩

end ToleranceBundle.Permission
