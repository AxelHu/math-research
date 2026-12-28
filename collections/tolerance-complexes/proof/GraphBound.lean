import ToleranceClocks.Lower

/-!
# The graph bound by unions of minimum covers

Keep the union A and the intersection B of a growing collection of
minimum covers.  An edge not contained in A is hit by B.  This is the
two-element case of the union-intersection argument for stable sets.
-/
noncomputable section
namespace ToleranceBundle
open Finset ToleranceClocks
open scoped Classical

variable {V α : Type} [DecidableEq V] {I : Finset α} {E : α → Finset V} {t : ℕ}

lemma cover_through (h : Critical t I E) {x : V} (hx : x ∈ I.biUnion E) :
    ∃ C : Finset V, x ∈ C ∧ #C ≤ t+1 ∧ Covers I E C := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  obtain ⟨D,hd,_,hw⟩ := h.1 i hi
  refine ⟨insert x D,mem_insert_self _ _,(card_insert_le _ _).trans (by omega),?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact ⟨x,he,mem_insert_self _ _⟩
  obtain ⟨z,hz,hzd⟩ := hw _ hj e
  exact ⟨z,hz,mem_insert_of_mem hzd⟩

lemma merge_hits {e A B C : Finset V} (he : #e = 2) (sub : B ⊆ A)
    (hn : ¬e ⊆ A ∪ C) (hb : Hits B e) (hc : Hits C e) : Hits (B ∩ C) e := by
  obtain ⟨z,hz,hout⟩ := not_subset.mp hn
  obtain ⟨x,hx,hb⟩ := hb
  obtain ⟨y,hy,hc⟩ := hc
  have hx' : x ∈ e.erase z := mem_erase.mpr
    ⟨fun h => hout (h ▸ mem_union_left _ (sub hb)), hx⟩
  have hy' : y ∈ e.erase z := mem_erase.mpr
    ⟨fun h => hout (h ▸ mem_union_right _ hc), hy⟩
  have small : #(e.erase z) ≤ 1 := by rw [card_erase_of_mem hz,he]
  have eq := card_le_one.mp small x hx' y hy'
  exact ⟨x,hx,mem_inter.mpr ⟨hb,eq.symm ▸ hc⟩⟩

lemma cover_bounds (h : Critical t I E) (he : ∀ i ∈ I, #(E i) = 2)
    (L : Finset V) (hl : L ⊆ I.biUnion E) :
    ∃ A B : Finset V, L ⊆ A ∧ B ⊆ A ∧ #A + #B ≤ 2*(t+1) ∧
      ∀ i ∈ I, ¬ E i ⊆ A → Hits B (E i) := by
  induction L using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi,_⟩ := not_cover h (D:=∅) (by simp)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(E i) by rw [he _ hi]; decide)
    obtain ⟨C,_,hc,hcov⟩ := cover_through h (mem_biUnion.mpr ⟨i,hi,hx⟩)
    exact ⟨C,C,empty_subset _,Subset.rfl,by omega,fun j hj _ => hcov j hj⟩
  | @insert x L _ ih =>
    obtain ⟨hx,hL⟩ := insert_subset_iff.mp hl
    obtain ⟨A,B,ha,hb,hn,hit⟩ := ih hL
    obtain ⟨C,hxC,hc,hcov⟩ := cover_through h hx
    have hm : Covers I E (B ∪ (A ∩ C)) := by
      intro i hi
      by_cases hs : E i ⊆ A
      · obtain ⟨z,hz,hzC⟩ := hcov i hi
        exact ⟨z,hz,mem_union_right _ (mem_inter.mpr ⟨hs hz,hzC⟩)⟩
      obtain ⟨z,hz,hzB⟩ := hit _ hi hs
      exact ⟨z,hz,mem_union_left _ hzB⟩
    have hmin : t < #(B ∪ (A ∩ C)) := lt_of_not_ge (fun e => h.2 _ e hm)
    refine ⟨A ∪ C,B ∩ C,insert_subset_iff.mpr
      ⟨mem_union_right _ hxC,ha.trans subset_union_left⟩,
      inter_subset_left.trans (hb.trans subset_union_left),?_,?_⟩
    · have eq := card_union_add_card_inter B (A ∩ C)
      rw [← inter_assoc,inter_eq_left.mpr hb] at eq
      have := card_union_add_card_inter A C
      omega
    intro i hi hne
    exact merge_hits (he i hi) hb hne (hit _ hi (fun e => hne (e.trans subset_union_left)))
      (hcov _ hi)

theorem graph_bound (t : ℕ) : eta 2 (t+1) ≤ 2*(t+1) := by
  obtain ⟨α,V,inst,I,E,h,he,eq⟩ := attained 1 t
  letI : DecidableEq V := inst
  obtain ⟨A,B,ha,_,hn,_⟩ := cover_bounds h he (I.biUnion E) Subset.rfl
  exact eq.le.trans ((card_le_card ha).trans ((Nat.le_add_right _ _).trans hn))

end ToleranceBundle
