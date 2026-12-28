import ProfileSharp
import LerayColours.Question

/-!
# The exact degree in the simultaneous link example

For each block, replace "omit at least one" by "include all". Dropping
that block's test in between gives an acyclic family. Vanishing in the
claimed degree would reach the one-set cochain complex at the end.
-/
noncomputable section
namespace ToleranceBundle.Blocks
open Finset LerayColours LerayColours.Example
open scoped Classical

variable {r b : ℕ} {k : Type*} [Field k]

def outside (r b : ℕ) := (univ : Finset (G r b)) \ C r b

@[simp] lemma mem_outside {v : G r b} : v ∈ outside r b ↔ v.2 ≠ 0 := by
  simp [outside]

lemma size_outside (r b : ℕ) : #(outside r b) = r*b := by
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,sizeC]
  simp [G,Nat.mul_add]

def shared (r b : ℕ) : Family (G r b) :=
  {S | S ⊆ outside r b ∧ ∀ i : Fin r, (C r b).erase (i,0) ∪ S ∈ K r b}

def state (b : ℕ) (A : Finset (Fin r)) : Family (G r b) :=
  {S | S ⊆ outside r b ∧ ∀ i, B b i ⊆ S ↔ i ∈ A}

theorem links (r b : ℕ) : shared r b = state b (∅ : Finset (Fin r)) := by
  ext S
  simp only [shared,state,Set.mem_setOf_eq]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h i
    refine ⟨fun he => False.elim ?_,fun he => (notMem_empty _ he).elim⟩
    exact h i (.inr ⟨i,mem_univ i,union_subset_union Subset.rfl he⟩)
  intro h i
  have hne : ¬ B b i ⊆ S := fun e => notMem_empty _ ((h i).mp e)
  obtain ⟨⟨j,v⟩,hv,hv'⟩ := not_subset.mp hne
  have hj : j = i := (inB.mp hv).1
  subst j
  have hv0 : v ≠ 0 := (inB.mp hv).2
  apply accepted hv0
  · intro hc
    rcases mem_union.mp hc with e|e
    · exact notMem_erase _ _ e
    exact mem_outside.mp (hs e) rfl
  intro hc
  rcases mem_union.mp hc with e|e
  · exact hv0 (inC.mp (mem_of_mem_erase e))
  exact hv' e

theorem step {A : Finset (Fin r)} {i : Fin r} (hi : i ∉ A) (hb : 1 ≤ b)
    {a : Arrow (G r b) k} {n : ℕ} (h : Van a (state b A) n) :
    Van a (state b (insert i A)) (n+1) := by
  let Q : Family (G r b) :=
    {S | S ⊆ outside r b ∧ ∀ j, j ≠ i → (B b j ⊆ S ↔ j ∈ A)}
  have hm : Middle Q := by
    intro R S T h1 h2 hR hT
    exact ⟨h2.trans hT.1,fun j hj =>
      ⟨fun e => (hT.2 j hj).mp (e.trans h2),fun e => ((hR.2 j hj).mpr e).trans h1⟩⟩
  have hp : Initial (state b A) Q := by
    refine ⟨fun _ e => ⟨e.1,fun j _ => e.2 j⟩,?_⟩
    intro S T hs hS hT
    refine ⟨hS.1,fun j => ⟨fun e => (hT.2 j).mp (e.trans hs),?_⟩⟩
    intro e
    exact (hS.2 j (by rintro rfl; exact hi e)).mpr e
  let x : G r b := (i,⟨1,by omega⟩)
  have hx : x ∈ outside r b :=
    mem_outside.mpr fun e => Nat.one_ne_zero (congrArg Fin.val e)
  have ht : Toggle Q x := by
    intro S
    have he (j : Fin r) (hj : j ≠ i) : B b j ⊆ insert x S ↔ B b j ⊆ S := by
      refine ⟨?_,fun h => h.trans (subset_insert _ _)⟩
      intro h y hy
      exact (mem_insert.mp (h hy)).resolve_left fun e =>
        hj ((inB.mp hy).1.symm.trans (congrArg Prod.fst e))
    simp only [Q,Set.mem_setOf_eq]
    simp only [insert_subset_iff,hx,true_and]
    refine and_congr_right fun _ => ?_
    exact forall_congr' fun j => forall_congr' fun hj => iff_congr (he j hj) Iff.rfl
  have he : Q \ state b A = state b (insert i A) := by
    ext S
    constructor
    · rintro ⟨hs,hn⟩
      refine ⟨hs.1,fun j => ?_⟩
      by_cases e : j = i
      · subst j
        refine ⟨fun _ => mem_insert_self _ _,fun _ => ?_⟩
        by_contra h'
        apply hn
        refine ⟨hs.1,fun t => ?_⟩
        by_cases e : t = i
        · subst t
          simp [hi,h']
        exact hs.2 t e
      simpa [e] using hs.2 j e
    intro hs
    refine ⟨⟨hs.1,fun j hj => ?_⟩,fun h' => hi ((h'.2 i).mp ((hs.2 i).mpr
      (mem_insert_self _ _)))⟩
    simpa [hj] using hs.2 j
  rw [← he]
  exact Van.right hm hp (ht.van hm _ _) h

lemma last (r b : ℕ) :
    state b (univ : Finset (Fin r)) = {outside r b} := by
  ext S
  constructor
  · intro hs
    apply Set.mem_singleton_iff.mpr
    refine Subset.antisymm hs.1 ?_
    intro x hx
    exact (hs.2 x.1).mpr (mem_univ _) (inB.mpr ⟨rfl,mem_outside.mp hx⟩)
  rintro rfl
  refine ⟨Subset.rfl,fun i => iff_of_true ?_ (mem_univ _)⟩
  exact fun _ h => mem_outside.mpr (inB.mp h).2

theorem obstruction (r : ℕ) (hb : 1 ≤ b) (a : Arrow (G r b) k) :
    ¬Van a (shared r b) (r*(b-1)) := by
  rw [links]
  intro h
  have hA (A : Finset (Fin r)) : Van a (state b A) (r*(b-1) + #A) := by
    induction A using Finset.induction_on with
    | empty => simpa using h
    | @insert i A hi ih =>
      rw [card_insert_of_notMem hi,← Nat.add_assoc]
      exact step hi hb ih
  have hv := hA univ
  rw [last,card_univ,Fintype.card_fin,← Nat.mul_succ,
      show (b-1).succ = b by omega,← size_outside] at hv
  exact top_class _ _ hv

lemma face_size {S : Finset (G r b)} (hs : S ∈ shared r b) :
    #S ≤ r*(b-1) := by
  rw [links] at hs
  have hn (i) : ¬ B b i ⊆ S := fun e => notMem_empty _ ((hs.2 i).mp e)
  have hu : S ⊆ univ.biUnion (fun i => B b i ∩ S) := by
    intro x hx
    exact mem_biUnion.mpr ⟨x.1,mem_univ _,
      mem_inter.mpr ⟨inB.mpr ⟨rfl,mem_outside.mp (hs.1 hx)⟩,hx⟩⟩
  have h (i : Fin r) (_ : i ∈ univ) : #(B b i ∩ S) ≤ b-1 := by
    have he := card_lt_card (show B b i ∩ S ⊂ B b i from
      ⟨inter_subset_left,fun e => hn i (e.trans inter_subset_right)⟩)
    rw [sizeB] at he
    omega
  have he := card_biUnion_le_card_mul univ (fun i => B b i ∩ S) _ h
  rw [card_univ,Fintype.card_fin] at he
  exact (card_le_card hu).trans he

/-- Sharpness in every characteristic, including blocks consisting of a single label. -/
theorem sharp_link (k : Type*) [Field k] {d : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hs : r+b = d+2) :
    Lower (K r b) ∧ Leray k (K r b) d ∧ C r b ∉ K r b ∧
    ∅ ∈ shared r b ∧ Leray k (shared r b) (r * (d+1-r)) ∧
    ∀ n < r * (d+1-r), ¬ Leray k (shared r b) n := by
  obtain ⟨hk,he⟩ := example_reg k hr hb hs
  rw [show d+1-r = b-1 by omega]
  refine ⟨hk,ordinary_iff.mpr he,fun h => h (.inl Subset.rfl),?_,?_,?_⟩
  · rw [links]
    refine ⟨empty_subset _,fun i => ?_⟩
    have hx : ¬B b i ⊆ ∅ := by
      intro h
      have := card_le_card h
      rw [sizeB,card_empty] at this
      omega
    simp [hx]
  · intro X n hn f hf hd _
    have hz : f = 0 := by
      funext S
      by_contra h
      have ht := face_size (hf _ h).1
      exact hn.not_ge ((hd _ h) ▸ ht)
    subst f
    refine ⟨0,fun _ h => (h rfl).elim,fun S _ => ?_⟩
    exact Arrow.vac _ (by intro i hi; rfl)
  intro n hn hl
  have hv := hl univ _ hn
  have hh : shared r b ∩ box univ = shared r b := by ext S; simp
  rw [hh] at hv
  exact obstruction _ hb _ hv


open LerayColours.Links in
/-- The size restriction and the incidence-cochain form of the link bound. -/
theorem simultaneous {V W : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] {L : Family (V ⊕ W)} {d : ℕ} {T : Finset V}
    (h : Lower L) (hr : Leray k L d) (ht : T.map tag ∉ L)
    (hn : T.Nonempty) (hR : (common L T).Nonempty) :
    #T ≤ d+1 ∧ Leray k (common L T) (#T * (d+1-#T)) := by
  refine ⟨?_, ordinary_iff.mpr (question h (ordinary_iff.mp hr) ht hn).2⟩
  let K' := univ.filter (fun S => S ∈ L)
  have he : faces K' = L := by
    ext S
    change S ∈ K' ↔ _
    simp [K']
  have hc : ToleranceTrees.Closed K' := by
    intro S U e hu
    change S ∈ faces K'
    rw [he]
    exact h e (mem_filter.mp hu).2
  obtain ⟨Z,hZ⟩ := hR
  have hb : Grid.boundaryOn K' (T.map tag) := by
    intro S hs
    change S ∈ faces K' ↔ S ≠ T.map tag
    rw [he]
    refine ⟨fun hS e => ht (e ▸ hS),fun e => ?_⟩
    obtain ⟨p,hp,hp'⟩ := not_subset.mp (show ¬ T.map (tag (W:=W)) ⊆ S from
      fun hh => e (Subset.antisymm hs hh))
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    apply h _ (hZ i hi)
    apply Subset.trans _ subset_union_left
    rw [map_erase]
    exact subset_erase.mpr ⟨hs,hp'⟩
  by_contra hn'
  have H : #(T.map (tag (W:=W))) = #T-1+1 := by rw [card_map]; omega
  exact Grid.obstruction k hc H hb (by omega : d < #T-1) (by rw [he];exact hr)

end ToleranceBundle.Blocks
