module
public import PriceFrame.Exchange

@[expose] public section

/-!
# Reachability of the unused coordinates

Any two free sets of largest total size yield a set Q of coordinates
which are unused somewhere along an exchange path. On Q, each of the
original two sets is an information set.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    {R : Submodule F (I → F)} {A B S T : Finset I}

/-- A packing into two independent sets, of maximum total size. -/
structure Packing (R : Submodule F (I → F)) (A B : Finset I) : Prop where
  first : Free R A
  second : Free R B
  sep : Disjoint A B
  bound : ∀ S T, Free R S → Free R T → Disjoint S T → S.card + T.card ≤ A.card + B.card

omit [DecidableEq I] in
theorem exists_packing (R : Submodule F (I → F)) : ∃ A B, Packing R A B := by
  classical
  let W := univ.filter fun t : Finset I × Finset I =>
    Free R t.1 ∧ Free R t.2 ∧ Disjoint t.1 t.2
  have h0 : (∅,∅) ∈ W := mem_filter.mpr
    ⟨mem_univ _, free_empty _, free_empty _, disjoint_empty_left _⟩
  obtain ⟨⟨A,B⟩, h, hm⟩ := exists_max_image W (fun t => t.1.card + t.2.card)
    ⟨_,h0⟩
  obtain ⟨ha,hb,hd⟩ := (mem_filter.mp h).2
  exact ⟨A,B,ha,hb,hd,fun S T hs ht hst =>
    hm (S,T) (mem_filter.mpr ⟨mem_univ _,hs,ht,hst⟩)⟩

omit [Fintype I] [DecidableEq I] in
lemma Packing.swap (h : Packing R A B) : Packing R B A :=
  ⟨h.second, h.first, h.sep.symm, fun S T hs ht hd =>
    (h.bound S T hs ht hd).trans_eq (Nat.add_comm _ _)⟩

omit [Fintype I] in
lemma Packing.move (h : Packing R A B) {i j : I} (hi : i ∈ A)
    (hj : j ∉ A) (hj' : j ∉ B) (he : Free R (insert j (A.erase i))) :
    Packing R (insert j (A.erase i)) B := by
  refine ⟨he,h.second,disjoint_insert_left.mpr ⟨hj',h.sep.mono_left (erase_subset ..)⟩,?_⟩
  intro S T hs ht hd
  rw [card_insert_of_notMem (fun hn => hj (mem_erase.mp hn).2), card_erase_of_mem hi,
    Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
  exact h.bound _ _ hs ht hd

/-- A step may make other changes, provided that every newly introduced
coordinate was unused in the previous configuration. -/
inductive Reach (R : Submodule F (I → F)) (A B : Finset I) : Finset I → Finset I → Prop
  | start (h : Packing R A B) : Reach R A B A B
  | step {S T U V} (h : Reach R A B S T) (hv : Packing R U V)
      (left : ∀ j ∈ U, j ∈ S ∨ (j ∉ S ∧ j ∉ T))
      (right : ∀ j ∈ V, j ∈ T ∨ (j ∉ S ∧ j ∉ T)) : Reach R A B U V

omit [Fintype I] [DecidableEq I] in
lemma Reach.pack (h : Reach R A B S T) : Packing R S T := by
  cases h with
  | start h => exact h
  | step _ hv _ _ => exact hv

open Classical in
def available (R : Submodule F (I → F)) (A B : Finset I) :=
  univ.filter fun j => ∃ S T, Reach R A B S T ∧ j ∉ S ∧ j ∉ T

lemma mem_available {j : I} :
    j ∈ available R A B ↔ ∃ S T, Reach R A B S T ∧ j ∉ S ∧ j ∉ T := by
  classical
  simp [available]

omit [DecidableEq I] [Fintype I] in
lemma Reach.swap (h : Reach R A B S T) : Reach R B A T S := by
  induction h with
  | start h => exact .start h.swap
  | step _ hv hl hr ih =>
    refine .step ih hv.swap ?_ ?_
    · exact fun j hj => (hr j hj).imp_right And.symm
    · exact fun j hj => (hl j hj).imp_right And.symm

lemma available_swap : available R A B = available R B A := by
  ext j
  rw [mem_available,mem_available]
  constructor <;> rintro ⟨S,T,h,hs,ht⟩ <;> exact ⟨T,S,h.swap,ht,hs⟩

/-- Every codeword vanishing on the retained part of one colour
vanishes at every currently unused coordinate. -/
lemma Reach.unused (h : Reach R A B S T) {v : I → F} (hv : v ∈ R)
    (hz : ∀ i ∈ S ∩ available R A B, v i = 0) {j : I} (hs : j ∉ S) (ht : j ∉ T) :
    v j = 0 := by
  by_contra hn
  rcases h.pack.first.exchange hv hn with hg | ⟨i,hi, hne, he⟩
  · have hc := h.pack.bound (insert j S) T hg h.pack.second
      (disjoint_insert_left.mpr ⟨ht,h.pack.sep⟩)
    rw [card_insert_of_notMem hs] at hc
    omega
  · have h' : Reach R A B (insert j (S.erase i)) T := by
      refine .step h (h.pack.move hi hs ht he) ?_ (fun _ hx => Or.inl hx)
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact Or.inr ⟨hs,ht⟩
      exact Or.inl (mem_erase.mp hx).2
    have hi' : i ∈ available R A B := by
      refine mem_available.mpr ⟨_,_,h',?_,disjoint_left.mp h.pack.sep hi⟩
      simp [show i ≠ j from fun heq => hs (heq ▸ hi)]
    exact hne (hz i (mem_inter.mpr ⟨hi,hi'⟩))

lemma Reach.propagate (h : Reach R A B S T) {v : I → F} (hv : v ∈ R)
    (hz : ∀ i ∈ A ∩ available R A B, v i = 0) :
    ∀ i ∈ S ∩ available R A B, v i = 0 := by
  induction h with
  | start _ => exact hz
  | step h _ hl _ ih =>
    intro i hi
    obtain ⟨hi,hq⟩ := mem_inter.mp hi
    rcases hl i hi with hx | ⟨hs,ht⟩
    · exact ih i (mem_inter.mpr ⟨hx,hq⟩)
    · exact h.unused hv ih hs ht

theorem detects_available {v : I → F} (hv : v ∈ R)
    (hz : ∀ i ∈ A ∩ available R A B, v i = 0) :
    ∀ i ∈ available R A B, v i = 0 := by
  intro i hi
  obtain ⟨S,T,h,hs,ht⟩ := mem_available.mp hi
  exact h.unused hv (h.propagate hv hz) hs ht

end
end PhasePrices.Frame
