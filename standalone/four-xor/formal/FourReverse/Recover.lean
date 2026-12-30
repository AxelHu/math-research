module

public import FourReverse.Cocycle

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

namespace Model

variable (R : Model L s X)

def sumPairs (L : I → Y →+ G) (B : I → Pairing G) :=
  ∑ i, pull (B i) (L i)

def localPhase (L : I → Y →+ G) (f : I → G → Angle) (z : Y) :=
  ∑ i, f i (L i z)

lemma pairs_apply (B : I → Pairing G) (z w : Y) :
    sumPairs L B z w = ∑ i, B i (L i z) (L i w) := by
  simp only [sumPairs, AddMonoidHom.finsetSum_apply, pull_apply]

include R in
/-- The reduction to pairings only needs pairwise surjectivity. -/
theorem recover_with_links [Finite G] (h : full L) :
    ∃ (B : I → Pairing G) (f : I → G → Angle),
      Refines (sumPairs L B) (s - localPhase L f) ∧
      ∀ i x x', R.linked i x x' → ∀ y, alt (B i) x y = alt (B i) x' y := by
  obtain ⟨m,hz,hc,hs,hl⟩ := R.project_with_links h
  choose B f he using fun i => straighten (m := m i) (hz i) (hc i)
  refine ⟨B,f,?_,?_⟩
  swap
  · intro i x u hu y
    have h' := hl i x u hu y
    rw [he, he, he, he, add_comm y x, add_comm y u, add_comm (f i y) (f i x),
      add_comm (f i y) (f i u)] at h'
    unfold alt
    rw [← sub_eq_zero]
    apply Eq.trans _ (sub_eq_zero.mpr h'.symm)
    abel
  intro z w
  have hd := hs z w
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, delta] at hd
  rw [pairs_apply]
  simp only [Pi.sub_apply, localPhase, map_add]
  rw [← sub_eq_zero]
  apply Eq.trans _ (sub_eq_zero.mpr hd.symm)
  abel

include R in
theorem recover [Finite G] (h : full L) :
    ∃ (B : I → Pairing G) (f : I → G → Angle),
      Refines (sumPairs L B) (s - localPhase L f) := by
  obtain ⟨B, f, hb, _⟩ := R.recover_with_links h
  exact ⟨B, f, hb⟩

end Model

lemma symmetric_total {B : Pairing Y} {q : Y → Angle}
    (hq : Refines B q) (z w : Y) : B z w = B w z := by
  apply add_left_cancel (a := q (z+w))
  rw [← hq, add_comm z, ← hq, add_comm]

lemma compatibility {T : Table G} {q : G × G → Angle} (hq : Refines T.total q) :
    T.Compatible := by
  intro x y
  have h := symmetric_total hq x y
  rw [Table.total_four, Table.total_four] at h
  unfold alt
  rw [← sub_eq_zero]
  apply Eq.trans _ (sub_eq_zero.mpr h)
  abel

end FourReverse
