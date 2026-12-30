module
public import CommutingLifts.ChromaticSliceFrames

/-!
# The only possible four-point residue is a two-torsion class on a clique
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {i j k l : V} {x y z : ℕ}

variable {G : Graph V} {s : Finset V}

/-- The only four-point state not removed by downward induction. -/
def middle (u : V → V → (V → ℕ) → P) (y : ℕ) (i j k l : V) :=
  four u i j k l (y+1) y

theorem Relations.middle_double (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hN : N = 2*y+2) : middle u y i j k l + middle u y i j k l = 0 := by
  have h0 := hu.ref4 h (y := y) (x := y+1) (by omega) (by omega)
  rw [show N-(y+1)=y+1 by omega] at h0
  exact h0

theorem Relations.middle_outer (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hy : 0<y) (hN : N = 2*y+2) : middle u y i j k l = middle u y i l k j := by
  have he := hu.step4 h hy (Nat.lt_succ_self y) (z := y) le_rfl (by omega)
  rw [hu.tie h.mid (by omega), zero_add] at he
  have hh : four u i l j k y (y+1) = middle u y i l k j := by
    unfold middle four
    rw [add_comm]
  rw [hh] at he
  exact add_left_cancel ((hu.middle_double h hN).trans he.symm)

theorem Relations.middle_eq (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hy : 0<y) (hN : N = 2*y+2) {a b c d : V} (h' : Distinct4 a b c d)
    (he : ({i,j,k,l} : Finset V) = {a,b,c,d}) :
    middle u y i j k l = middle u y a b c d := by
  have mid {v w x z : V} (hd : Distinct4 v w x z) :
      middle u y v w x z = middle u y v x w z := by
    exact hu.mid4 hd (by omega) (by omega)
  have last {v w x z : V} (hd : Distinct4 v w x z) :
      middle u y v w x z = middle u y v w z x :=
    (mid hd).trans ((hu.middle_outer hd.mid hy hN).trans (mid hd.last.mid))
  exact frame_eq (middle u y) (fun _ ↦ hu.four_flip _ _ _ _ _ _) mid last h' h he

omit [Fintype V] in
theorem complete_frame (h : #s = 4) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ k l, Distinct4 i j k l ∧ ({i,j,k,l} : Finset V) = s := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have h2 : #((s.erase i).erase j) = 2 := by
    rw [card_erase_of_mem hj', card_erase_of_mem hi, h]
  obtain ⟨k,l,_,he⟩ := card_eq_two.mp h2
  have hh : ({i,j,k,l} : Finset V) = s := by
    rw [← he, insert_erase hj', insert_erase hi]
  exact ⟨k,l,Distinct4.of_card (by rw [hh,h]),hh⟩

theorem middle_complete {f : Test G N 1 P} (hf : Descends f) (h : Distinct4 i j k l)
    (hy : 0<y) (hN : N = 2*y+2) (hp : middle (readPair f) y i j k l ≠ 0) :
    Complete G {i,j,k,l} := by
  intro a ha b hb hab
  by_contra hn
  obtain ⟨c,d,hd,he⟩ := complete_frame h.card ha hb hab.ne
  apply hp
  rw [((descends_iff f).mp hf).middle_eq h hy hN hd he.symm]
  exact read_absent f (by rwa [min_eq_left hab.le, max_eq_right hab.le]) _

/-- For even truncations above four the higher group is nonzero
exactly when the graph contains a clique of size four. -/
theorem not_surj_iff_four (G : Graph V) (hN : 4 ≤ N) (hn : N%2=0) :
    ¬ Function.Surjective (first G N 1) ↔ ∃ s, #s = 4 ∧ Complete G s := by
  constructor
  · intro h
    by_contra he
    apply h
    have hd : NoMiddle (cls G N 1) N := by
      intro i j k l y h4 hy hny
      by_contra hp
      exact he ⟨_, h4.card, middle_complete (descends_mkQ G N 1) h4 hy hny hp⟩
    exact surj_of_classes fun e ↦ (cls_relations G N 1).zero_of_noMiddle hd (by omega)
      e.ordered.ne e.left e.right e.weight
  · rintro ⟨s,hc,hg⟩
    exact sharp (by omega) hn hc hg

end ChromaticSlice

end
end CommutingLifts
