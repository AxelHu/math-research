module

public import FourClasses.Rank
public import FourReverse.Scalars

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame


variable {G : Type*} [AddCommGroup G] {m : G → G → Angle}

def Law (m : G → G → Angle) : Prop :=
  ∀ x y z, m x y + m (x+y) z = m y z + m x (y+z)

lemma Law.first (h : Law m) (x y z : G) :
    m (x+y) z - m z (x+y) = m x z - m z x + (m y z - m z y) := by
  have he (a b c : G) : m (a+b) c = m b c + m a (b+c) - m a b :=
    eq_sub_of_add_eq' (h a b c)
  have hf (a b c : G) : m a (b+c) = m a b + m (a+b) c - m b c :=
    eq_sub_of_add_eq' (h a b c).symm
  rw [he x y z, hf z x y, add_comm y z, hf x z y, add_comm z x]
  abel

lemma Law.second (h : Law m) (x y z : G) :
    m x (y+z) - m (y+z) x = m x y - m y x + (m x z - m z x) := by
  rw [← neg_sub, h.first]
  abel

def skew (m : G → G → Angle) (h : Law m) : Pairing G :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => m x y - m y x) (h.second x))
    (fun x y => AddMonoidHom.ext (h.first x y))

lemma skew_apply (h : Law m) (x y : G) : skew m h x y = m x y - m y x := rfl

/-- A normalized multiplier differs from a pairing by a local coboundary. -/
theorem straighten [Finite G] (hz : ∀ y, m 0 y = 0) (h : Law m) :
    ∃ (P : Pairing G) (a : G → Angle),
      ∀ x y, m x y = P x y + (a x + a y - a (x+y)) := by
  have ha (x : G) : skew m h x x = 0 := sub_self _
  obtain ⟨P,hP,_⟩ := FourClasses.half_polarization ha
  let S : SymmetricCocycle G := {
    form x y := m x y - P x y
    symm := by
      intro x y
      have he : P x y - P y x = m x y - m y x := hP x y
      rw [sub_eq_sub_iff_add_eq_add]
      rw [sub_eq_sub_iff_add_eq_add] at he
      rw [← he, add_comm]
    zero := by intro y; simp [hz]
    law := by
      intro x y z
      simp only [map_add, AddMonoidHom.add_apply]
      rw [sub_add_sub_comm, h x y z]
      abel
  }
  obtain ⟨a,he⟩ := integrate S
  refine ⟨P,a,fun x y => ?_⟩
  have hu : a x + a y = a (x+y) + (m x y - P x y) := he x y
  rw [hu]
  abel

end FourReverse
