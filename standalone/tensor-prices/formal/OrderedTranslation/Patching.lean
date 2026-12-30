module

public import OrderedPhases.Counts

@[expose] public section

/-!
# Patching independent blocks of ordered tests

A map on the input which preserves a block and collapses the other
blocks to constants lets us correct one block at a time. All corrected
words have the same prescribed integer counts. The extra length of
each correction is exactly the length of the initial reference word
plus that of the given block word.
-/

namespace OrderedPhases.Patching

variable {X J I D : Type*} [DecidableEq X] [Fintype X]

def transport (T : X → X) (w : Word X) : Word X := w.map (Prod.map T T)

theorem count_transport (T : X → X) (w : Word X) :
    count (transport T w) = eval (fun x => Pi.single (T x) 1) (count w) := by
  rw [eval_count]
  simp [count,signed,transport,List.map_map,Function.comp_def]

omit [DecidableEq X] [Fintype X] in
theorem read_transport {G : Type*} [Group G] (u : X → G) (T : X → X) (w : Word X) :
    readWord u (transport T w) = readWord (fun x => u (T x)) w := by
  simp [readWord,transport,List.map_map,Function.comp_def]

variable (L : J → X → D) (a : J → I) (S : Finset I)

/-- Only blocks indexed by S need selectors. Any remaining columns
are required to be constant. -/
structure Selectors (T : I → X → X) : Prop where
  keep : ∀ i ∈ S, ∀ j, a j = i → ∀ x, L j (T i x) = L j x
  drop : ∀ i ∈ S, ∀ j, a j ∈ S → a j ≠ i → ∃ b, ∀ x, L j (T i x) = b
  outside : ∀ j, a j ∉ S → ∃ b, ∀ x, L j x = b

theorem patch_word {T : I → X → X} (sel : Selectors L a S T)
    (v : Word X) (w : I → Word X)
    (hw : ∀ i ∈ S, count (w i) = count v ∧
      ∀ j, a j = i → readWord (fun x => FreeGroup.of (L j x)) (w i) = 1) :
    ∃ u, Cancels L u ∧ count u = count v ∧
      u.length = v.length + ∑ i ∈ S, (v.length + (w i).length) := by
  classical
  let read (j : J) := fun x => FreeGroup.of (L j x)
  have step (s : Finset I) (hs : s ⊆ S) :
      ∃ u, count u = count v ∧
        u.length = v.length + ∑ i ∈ s, (v.length + (w i).length) ∧
        ∀ j, a j ∈ S → readWord (read j) u =
          if a j ∈ s then 1 else readWord (read j) v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,rfl,by simp,fun j _ => by simp⟩
    | @insert i s hi ih =>
      have hiS := hs (Finset.mem_insert_self i s)
      obtain ⟨u,hc,hl,hr⟩ := ih ((Finset.subset_insert i s).trans hs)
      refine ⟨u ++ transport (T i) (opposite v ++ w i),?_,?_,?_⟩
      · rw [count_append,count_transport,count_append,count_opposite,
          (hw i hiS).1,hc,neg_add_cancel,map_zero,add_zero]
      · simp [transport,opposite,hl,Finset.sum_insert hi]
        omega
      intro j hj
      rw [readWord_append,hr j hj,read_transport]
      by_cases he : a j = i
      · have hk : (fun x => read j (T i x)) = read j := by
          funext x
          simp only [read,sel.keep i hiS j he]
        rw [hk,readWord_append,readWord_opposite,(hw i hiS).2 j he]
        simp [he,hi]
      obtain ⟨b,hb⟩ := sel.drop i hiS j hj he
      have hd : readWord (fun x => read j (T i x)) (opposite v ++ w i) = 1 := by
        simp [readWord,read,hb]
      simp [hd,he]
  obtain ⟨u,hc,hl,hr⟩ := step S (Finset.Subset.refl S)
  refine ⟨u,?_,hc,hl⟩
  intro j
  by_cases hj : a j ∈ S
  · exact (hr j hj).trans (ite_eq_left hj)
  obtain ⟨b,hb⟩ := sel.outside j hj
  simp [readWord,hb]

theorem lifts [Nonempty X] [Nonempty J] [DecidableEq D] {T : I → X → X}
    (sel : Selectors L a S T)
    (h : ∀ i ∈ S, Lifts (fun j : {j // a j = i} => L j.val)) : Lifts L := by
  classical
  intro z hz
  have hsum : ∑ x, z x = 0 := by
    obtain ⟨j⟩ := ‹Nonempty J›
    have hh := Finset.sum_congr (s₁ := Finset.univ.image (L j)) rfl
      (fun s _ => (mem_relations L z).mp hz j s)
    rw [Finset.sum_comm] at hh
    have hin (x : X) := Finset.mem_image_of_mem (L j) (Finset.mem_univ x)
    simpa [hin] using hh
  obtain ⟨v,hv,_⟩ := reference_word (Classical.arbitrary X) z hsum
  have exists_word (i : I) : ∃ w : Word X, i ∈ S → count w = count v ∧
      ∀ j, a j = i → readWord (fun x => FreeGroup.of (L j x)) w = 1 := by
    by_cases hi : i ∈ S
    · have hz' : z ∈ relations (fun j : {j // a j = i} => L j.val) := by
        rw [mem_relations]
        exact fun j s => (mem_relations L z).mp hz j.val s
      obtain ⟨w,hw,hc⟩ := h i hi z hz'
      exact ⟨w,fun _ => ⟨hc.trans hv.symm,fun j hj => hw ⟨j,hj⟩⟩⟩
    exact ⟨v,fun ha => (hi ha).elim⟩
  choose w hw using exists_word
  obtain ⟨u,hu,hc,_⟩ := patch_word L a S sel v w hw
  exact ⟨u,hu,hc.trans hv⟩

end OrderedPhases.Patching
