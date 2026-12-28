module
public import CommutingLifts.CommonGraphsPositive
public import CommutingLifts.CommonGraphsShared

/-!
# The explicit simultaneous expansion supplies the rigid reference measure
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Cuts
open Net
open scoped Classical
variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def Directed (G : Net (Fin n)) (s : Finset (Fin n)) (f : Fin n → Fin n → Prop) :=
  ∀ ⦃x y⦄, x < y → (G.Adj x y ↔ x ∈ s ∧ y ∉ s ∧ f x y)

namespace Directed
variable {G : Net (Fin n)} {s : Finset (Fin n)} {f : Fin n → Fin n → Prop}
variable (h : Directed G s f)
include h

theorem basis : G.Basis univ s := by
  refine ⟨subset_univ _,?_,?_⟩
  · intro x y e
    rcases lt_or_gt_of_ne e.ne with l|l
    · exact .inl ((h l).mp e.edge).1
    exact .inr ((h l).mp e.symm.edge).1
  intro x y e
  rcases lt_or_gt_of_ne e.ne with l|l
  · exact ((h l).mp e.edge).2.1 e.right
  exact ((h l).mp e.symm.edge).2.1 e.left

theorem nb {x y : Fin n} (hx : x ∈ s) :
    y ∈ G.nb univ x ↔ x < y ∧ y ∉ s ∧ f x y := by
  rw [mem_nb, and_iff_right (mem_univ _)]
  constructor
  · intro e
    rcases lt_or_gt_of_ne (G.ne e) with l|l
    · exact ⟨l,((h l).mp e).2⟩
    exact (((h l).mp (G.flip e)).2.1 hx).elim
  exact fun ⟨l,u⟩ => (h l).mpr ⟨hx,u⟩

end Directed

namespace Endpoints
variable (E : Endpoints n)

theorem left_type {i j : Fin n} (hij : i < j) (hj : j ∈ E.through) :
    (graph (complete n) {i,j}).net.Calibrated univ := by
  let G := (graph (complete n) {i,j}).net
  have h : Directed G {i,j} (fun _ _ => True) := by
    intro x y he
    simp [G,Multi.net,he.ne,edge_of_lt _ he,graph,complete]
  have p : G.Two univ i j := ⟨hij.ne,h.basis⟩
  have hR := fun {y} => h.nb (x:=j) (y:=y) (by simp)
  have hL := fun {y} => h.nb (x:=i) (y:=y) (by simp)
  have jb := E.through_lt j hj
  have jz := jb.trans E.bz
  apply p.symm.nested
  · have hs : ({E.b,E.z} : Finset (Fin n)) ⊆ G.nb univ j := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hR.mpr ⟨jb, by simp [jb.ne', (hij.trans jb).ne'], trivial⟩
      exact hR.mpr ⟨jz, by simp [jz.ne', (hij.trans jz).ne'], trivial⟩
    simpa [card_pair E.bz.ne] using card_le_card hs
  intro x hx
  obtain ⟨l,t⟩ := hR.mp hx
  exact hL.mpr ⟨hij.trans l,t⟩

theorem right_type {i : Fin n} (hi : i ∈ E.before) :
    (clipped (complete n) i E.b E.z).net.Calibrated univ := by
  let G := (clipped (complete n) i E.b E.z).net
  have h : Directed G {i,E.b} (fun x y => ¬ (x = i ∧ y = E.z)) := by
    intro x y he
    by_cases hx : x = i ∧ y = E.z
    · obtain ⟨rfl,rfl⟩ := hx
      simp [G,Multi.net,edge_of_lt _ he,clipped]
    simp [G,Multi.net,edge_of_lt _ he,clipped,hx,graph,complete,he.ne]
  have ia := E.small i hi
  have ib := ia.trans E.ab
  have p : G.Two univ i E.b := ⟨ib.ne,h.basis⟩
  have hR := fun {y} => h.nb (x:=E.b) (y:=y) (by simp)
  have hL := fun {y} => h.nb (x:=i) (y:=y) (by simp)
  have he : G.nb univ E.b = {E.z} := by
    ext x
    rw [hR,mem_singleton]
    constructor
    · intro hx
      rcases E.at_end x with hx'|hx'
      · rcases mem_insert.mp hx' with rfl|hu
        · exact hx.1.false.elim
        exact (hx.1.asymm (E.through_lt x hu)).elim
      exact hx'
    rintro rfl
    exact ⟨E.bz,by simp [E.bz.ne',(ib.trans E.bz).ne'],by simp [ib.ne']⟩
  apply p.symm.separated
  · rw [Net.degree,he,card_singleton]
  · exact card_pos.mpr ⟨E.a,hL.mpr ⟨ia,by simp [ia.ne',E.ab.ne],by simp [E.az.ne]⟩⟩
  rw [he,disjoint_singleton_left,hL]
  simp

def reference (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    Bag (Fin n) R where
  I := E.Index
  finite := inferInstanceAs (Fintype E.Index)
  graph i := (E.family (complete n) i).net
  weight _ := 1
  pos _ := zero_lt_one

theorem calibrated (i : (E.reference R).I) : ((E.reference R).graph i).Calibrated univ := by
  change E.Index at i
  rcases i with p|i
  · obtain ⟨_,hj,hij⟩ := in_pairs.mp p.property
    exact E.left_type hij hj
  exact E.right_type i.property

theorem full : Full (E.reference R) 2 := by
  have ha : Interval (complete n) := fun _ _ _ _ _ _ => ⟨rfl,rfl⟩
  have he (c : Labels n) : (profile (complete n) 2 c).map (Int.castRingHom R) =
      ∑ i : E.Index, C (1:R) * X ^ (E.family (complete n) i).score c := by
    simp [E.expansion (complete n) ha c,Polynomial.map_sum]
  intro c
  refine (he c).trans ?_
  refine sum_congr rfl fun i _ => ?_
  have ht := fits (fun _ => zero_lt_one) he i
  dsimp [reference]
  rw [ht.normalize]

end Endpoints
end Cuts

end CommonGraphs

end
end CommutingLifts
