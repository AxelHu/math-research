import PenultimateEven.Blocks

/-! Extract the initial numbered seven-vertex window from two disjoint
triangles.  The seven-graph exclusion then contradicts consistency. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace PenultimateEven
open Seven

private def left : Finset V := {1,2,3}
private def right : Finset V := {4,5,6}

private theorem partition : (univ : Finset V) = insert 0 (left ∪ right) := by decide +kernel

private theorem table :
    (∀ j, graph 0 0 j = true ↔ j ≠ 0) ∧
    (∀ i ∈ left, ∀ j, graph 0 i j = true ↔ j = 0 ∨ j ≠ i ∧ j ∈ left) ∧
    (∀ i ∈ right, ∀ j, graph 0 i j = true ↔ j = 0 ∨ j ≠ i ∧ j ∈ right) := by
  decide +kernel

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {c : ι}
variable {A B : Finset ι}

theorem seed (R : Four a P) (zero : ∀ i, a i = 0) (hg : P g)
    (U : Universal g c) (HA : Block g c A) (HB : Block g c B) (dis : Disjoint A B) :
    Occurs P (graph 0) := by
  obtain ⟨x,y,z,_,_,_,hA⟩ := card_eq_three.mp HA.size
  obtain ⟨r,s,t,_,_,_,hB⟩ := card_eq_three.mp HB.size
  let f : V → ι := fun i => match i.val with
    | 0 => c
    | 1 => x
    | 2 => y
    | 3 => z
    | 4 => r
    | 5 => s
    | _ => t
  have h0 : f 0 = c := rfl
  have eqA : left.image f = A := by rw [hA]; simp [left,f]
  have eqB : right.image f = B := by rw [hB]; simp [right,f]
  have eq : univ.image f = insert c (A ∪ B) := by
    rw [partition, image_insert, image_union, eqA, eqB, h0]
  have hc : c ∉ A ∪ B := fun h => (mem_union.mp h).elim HA.missing HB.missing
  have ct : (univ.image f).card = (univ : Finset V).card := by
    rw [eq,card_insert_of_notMem hc,card_union_of_disjoint dis,HA.size,HB.size,
      card_univ,Fintype.card_fin]
  have inj : Function.Injective f := fun i j e =>
    (card_image_iff.mp ct) (mem_univ i) (mem_univ j) e
  have inside (i j : V) {F : Finset V} (H : Block g c (F.image f)) (hi : i ∈ F) :
      f j ∈ g (f i) ↔ j = 0 ∨ j ≠ i ∧ j ∈ F := by
    have hi' := mem_image_of_mem f hi
    rw [H.rows _ hi',mem_insert,mem_erase,← h0]
    simp [inj.eq_iff]
  have both (i : V) (hi : i ≠ 0) : i ∈ left ∨ i ∈ right := by
    have hu : i ∈ (univ : Finset V) := mem_univ _
    rw [partition,mem_insert,mem_union] at hu
    exact hu.resolve_left hi
  have closed (i : V) (hi : i ≠ 0) : g (f i) ⊆ univ.image f := by
    rw [eq]
    rcases both i hi with hl | hr
    · have hm : f i ∈ A := eqA ▸ mem_image_of_mem f hl
      rw [HA.rows _ hm]
      exact insert_subset_insert c ((erase_subset _ _).trans subset_union_left)
    have hm : f i ∈ B := eqB ▸ mem_image_of_mem f hr
    rw [HB.rows _ hm]
    exact insert_subset_insert c ((erase_subset _ _).trans subset_union_right)
  refine ⟨f,g,inj,hg,?_,?_⟩
  · intro i j
    by_cases hi : i = 0
    · rw [hi,h0,table.1]
      exact ⟨fun h he => R.rules.loopless hg c (by rw [he,h0] at h; exact h),
        fun ne => U _ (inj.ne ne)⟩
    rcases both i hi with hl | hr
    · rw [table.2.1 i hl j]
      exact inside i j (by rw [eqA]; exact HA) hl
    rw [table.2.2 i hr j]
    exact inside i j (by rw [eqB]; exact HB) hr
  intro u hu
  have ne : u ≠ c := outside_ne hu 0
  refine ⟨R.leaves zero hg U ne,0,?_⟩
  intro j
  constructor
  · intro hj
    by_contra hn
    have hm := closed j hn (R.rules.symm hg _ _ hj)
    obtain ⟨l,_,he⟩ := mem_image.mp hm
    exact hu ⟨l,he⟩
  intro hj
  rw [hj,h0]
  exact R.rules.symm hg _ _ (U _ ne)

theorem Four.inconsistent (R : Four a P) (hs : 6 ≤ Fintype.card ι) :
    ¬Consistent P := by
  intro T
  obtain ⟨zero,g,c,hg,universal,_⟩ := R.star hs
  have H : Closed P := R.closed hs zero T
  obtain ⟨A,B,HA,HB,dis⟩ := R.two_blocks zero H hg universal hs
  exact Seven.no_two_triangles (projection R H) (seed R zero hg universal HA HB dis)

end PenultimateEven
