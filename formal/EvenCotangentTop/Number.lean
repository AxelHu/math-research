import EvenCotangentTop.Joint
import EvenCotangentTop.Paths

/-! Identify the abstract exception with the graph of the two paths. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

open Paths

def adjacentSet (i : Vertex) : Finset Vertex :=
  match i.val with
  | 0 => {1,3,4,5,6,7}
  | 1 => {0,3,4}
  | 2 => {5,6,7}
  | 3 => {0,1}
  | 4 => {0,1}
  | _ => {0,2}

theorem adjacentSet_spec :
    ∀ i j : Vertex, j ∈ adjacentSet i ↔ initial i j = true := by decide +kernel

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {g : Graph ι} {v w b : ι}

theorem Eight.number (E : Eight g v w b) (sym : ∀ i k, i ∈ g k → k ∈ g i) :
    ∃ f : Vertex ≃ ι, ∀ i j, f j ∈ g (f i) ↔ initial i j = true := by
  obtain ⟨z₃,z₄,_,hw⟩ := card_eq_two.mp E.sideCount
  obtain ⟨z₅,z₆,z₇,_,_,_,hb⟩ := card_eq_three.mp E.otherCount
  let f : Vertex → ι := fun i => match i.val with
    | 0 => v
    | 1 => w
    | 2 => b
    | 3 => z₃
    | 4 => z₄
    | 5 => z₅
    | 6 => z₆
    | _ => z₇
  have hl : lows g = (g w ∩ lows g) ∪ g b := by
    ext i
    constructor
    · intro hi
      rcases E.leaf i hi with p | p
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨sym _ _ (by simp [p]), hi⟩))
      exact mem_union.mpr (Or.inr (sym _ _ (by simp [p])))
    intro hi
    exact (mem_union.mp hi).elim (fun hm => (mem_inter.mp hm).2) (fun hm => E.isolated hm)
  rw [hw, hb] at hl
  have hsur : Function.Surjective f := by
    intro i
    by_cases hi : i ∈ lows g
    · rw [hl] at hi
      simp only [mem_union, mem_insert, mem_singleton] at hi
      rcases hi with (h | h) | (h | h | h)
      · exact ⟨3, h.symm⟩
      · exact ⟨4, h.symm⟩
      · exact ⟨5, h.symm⟩
      · exact ⟨6, h.symm⟩
      exact ⟨7, h.symm⟩
    rcases E.all i hi with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    exact ⟨2, h.symm⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsur, by
      rw [E.size sym]; exact Fintype.card_fin 8⟩
  have gv : g v = {w,z₃,z₄,z₅,z₆,z₇} := by
    rw [E.centers, hl]
    ext i
    simp only [mem_insert,mem_singleton,mem_union,or_assoc]
  have gw : g w = {v,z₃,z₄} := by rw [E.side, hw]
  have first (i : ι) (hi : i ∈ ({z₃,z₄} : Finset ι)) : g i = {v,w} := by
    rw [← hw] at hi
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    exact low_pair h2 (sym _ _ (by rw [E.centers]; exact mem_insert_of_mem h2))
      (sym _ _ h1) E.diff.1
  have second (i : ι) (hi : i ∈ ({z₅,z₆,z₇} : Finset ι)) : g i = {v,b} := by
    rw [← hb] at hi
    have h2 := E.isolated hi
    exact low_pair h2 (sym _ _ (by rw [E.centers]; exact mem_insert_of_mem h2))
      (sym _ _ hi) E.diff.2.1.symm
  have h3 := first z₃ (by simp)
  have h4 := first z₄ (by simp)
  have h5 := second z₅ (by simp)
  have h6 := second z₆ (by simp)
  have h7 := second z₇ (by simp)
  have table (i : Vertex) : g (f i) = (adjacentSet i).image f := by
    fin_cases i <;> simp [f, adjacentSet, gv, gw, hb, h3, h4, h5, h6, h7]
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro i j
  change f j ∈ g (f i) ↔ _
  rw [table, mem_image, ← adjacentSet_spec]
  constructor
  · rintro ⟨k, hk, he⟩
    exact hbij.1 he ▸ hk
  exact fun hj => ⟨j, hj, rfl⟩

end EvenCotangentTop
