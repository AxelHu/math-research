module

public import FourClasses.Kernel

@[expose] public section

/-! # Local equivalence and independence of every polarization choice -/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G]
variable {D : Diagonal G} {A A' : Pairing G} {B B' : Fin 4 → Pairing G}
variable {s t : G × G → Angle}

theorem Local.sub (hs : Local D s) (ht : Local D t) : Local D (s - t) := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨g,hg⟩ := ht
  refine ⟨f - g,fun x => ?_⟩
  simp only [Pi.sub_apply, hf, hg]
  abel

theorem Polarizes.sub (hb : Polarizes D A B) (hc : Polarizes D A' B') :
    Polarizes D (A - A') (B - B') := by
  intro i x y
  rw [forms_value (hb.admissible.sub hc.admissible) i]
  have h := hb i x y
  have k := hc i x y
  rw [forms_value hb.admissible] at h
  rw [forms_value hc.admissible] at k
  simp only [Pi.sub_apply, AddMonoidHom.sub_apply, ← h, ← k, alt]
  abel

theorem Represents.sub (hs : Represents D A s) (ht : Represents D A' t) :
    Represents D (A - A') (s - t) := by
  obtain ⟨B,q,hb,hq,hs'⟩ := hs
  obtain ⟨B',q',hc,hq',ht'⟩ := ht
  refine ⟨_,q - q',hb.sub hc,?_,?_⟩
  · intro x y
    simp only [Pi.sub_apply, Table.total_four]
    rw [show q x - q' x + (q y - q' y) = (q x + q y) - (q' x + q' y) by abel,
      hq,hq',Table.total_four,Table.total_four]
    simp only [Diagonal.table, Pi.sub_apply, AddMonoidHom.sub_apply]
    abel
  · rw [show s - t - (q - q') = (s - q) - (t - q') by abel]
    exact hs'.sub ht'

theorem Local.add (hs : Local D s) (ht : Local D t) : Local D (s + t) := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨g,hg⟩ := ht
  refine ⟨f + g,fun x => ?_⟩
  simp only [Pi.add_apply, hf, hg]
  abel

theorem Admissible.add (ha : Admissible D A) (hb : Admissible D A') :
    Admissible D (A+A') := by
  constructor
  · intro x
    simp [ha.1, hb.1]
  · intro x
    simp [ha.2, hb.2]

theorem Polarizes.add (hb : Polarizes D A B) (hc : Polarizes D A' B') :
    Polarizes D (A + A') (B + B') := by
  intro i x y
  rw [forms_value (hb.admissible.add hc.admissible) i]
  have h := hb i x y
  have k := hc i x y
  rw [forms_value hb.admissible] at h
  rw [forms_value hc.admissible] at k
  simp only [Pi.add_apply, AddMonoidHom.add_apply, ← h, ← k, alt]
  abel

theorem Represents.add (hs : Represents D A s) (ht : Represents D A' t) :
    Represents D (A + A') (s + t) := by
  obtain ⟨B,q,hb,hq,hs'⟩ := hs
  obtain ⟨B',q',hc,hq',ht'⟩ := ht
  refine ⟨_,q + q',hb.add hc,?_,?_⟩
  · intro x y
    simp only [Pi.add_apply, Table.total_four]
    rw [show q x + q' x + (q y + q' y) = (q x + q y) + (q' x + q' y) by abel,
      hq,hq',Table.total_four,Table.total_four]
    simp only [Diagonal.table, Pi.add_apply, AddMonoidHom.add_apply]
    abel
  · rw [show s + t - (q + q') = (s - q) + (t - q') by abel]
    exact hs'.add ht'

theorem Represents.admissible (hs : Represents D A s) : Admissible D A := by
  obtain ⟨_,_,hb,_⟩ := hs
  exact hb.admissible

theorem Represents.local_iff [Finite G] (hs : Represents D A s) :
    Local D s ↔ Kernel D A := by
  obtain ⟨B,q,hb,hq,hl⟩ := hs
  rw [← kernel_iff hb hq]
  constructor
  · intro h
    simpa using h.sub hl
  · intro h
    simpa using hl.add h

theorem Represents.equivalent_iff [Finite G] (hs : Represents D A s)
    (ht : Represents D A' t) : Local D (s - t) ↔ Kernel D (A - A') :=
  (hs.sub ht).local_iff

theorem Represents.same_class [Finite G] (hs : Represents D A s)
    (ht : Represents D A t) : Local D (s - t) := by
  rw [hs.equivalent_iff ht, sub_self]
  exact ⟨0, fun x y => by simp [alt], fun x y => by simp⟩

theorem Represents.local_add (hs : Represents D A s) (ht : Local D t) :
    Represents D A (s + t) := by
  obtain ⟨B,q,hb,hq,hl⟩ := hs
  exact ⟨B,q,hb,hq,by rw [add_sub_right_comm]; exact hl.add ht⟩

end FourClasses
end
