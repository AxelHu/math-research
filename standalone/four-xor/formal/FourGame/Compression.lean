module

public import FourGame.Perfect
public import FourGame.Radical
public import FourGame.Weyl

@[expose] public section

/-!
# Compressing the regular representation

Both control branches respect the label map. This transports the
termwise identity in the regular representation to the smaller basis.
The label map need not be injective, so nonvanishing is proved separately.
-/

noncomputable section

namespace FourGame

open Monomial

abbrev SmallLabels (G : Type*) := Fin 4 → Bool × WeylBasis G

namespace Table

variable {G : Type*} [AddCommGroup G] {T : Table G}

structure Compression (T : Table G) where
  localModel : ∀ i, Presentation (T.mult i)

theorem compression (h : ∀ i, Nonempty (Presentation (T.form i))) :
    Nonempty T.Compression := by
  have hp (i) : Nonempty (Presentation (T.mult i)) := by
    fin_cases i
    · exact h 0
    · exact h 1
    · exact ⟨(h 2).some.opposite⟩
    exact ⟨(h 3).some.opposite⟩
  exact ⟨⟨fun i => (hp i).some⟩⟩

namespace Compression

variable (C : T.Compression) (P : T.Phases)

def encode (i : Fin 4) (y : Bool × G) : Bool × WeylBasis G :=
  (y.1,(C.localModel i).label y.2)

def tuple (y : Labels G) : SmallLabels G := fun i => C.encode i (y i)

def localOp (i : Fin 4) (d : G) : Monomial (WeylBasis G) where
  perm := (C.localModel i).shift d
  angle t := P.a i d + (C.localModel i).phase d t

def site (i : Fin 4) (d : G) : Monomial (Bool × WeylBasis G) :=
  (C.localOp P i d).control

def joint (x : G × G) : Monomial (SmallLabels G) :=
  tensor fun i => C.site P i (T.read i x)

theorem site_order (i : Fin 4) (d : G) : (C.site P i d).IsInvolution :=
  control_involution _

theorem site_forward (i : Fin 4) (d y : G) :
    (C.site P i d).perm (C.encode i (false,y)) =
      C.encode i ((P.site i d).perm (false,y)) ∧
    (C.site P i d).angle (C.encode i (false,y)) = (P.site i d).angle (false,y) := by
  change (true, (C.localModel i).shift d ((C.localModel i).label y)) =
    (true, (C.localModel i).label (d+y)) ∧
    P.a i d + (C.localModel i).phase d ((C.localModel i).label y) =
      P.a i d + T.mult i d y
  rw [(C.localModel i).translate, (C.localModel i).evaluate]
  exact ⟨rfl,rfl⟩

theorem site_both (i : Fin 4) (d : G) (b : Bool × G) :
    (C.site P i d).perm (C.encode i b) = C.encode i ((P.site i d).perm b) ∧
    (C.site P i d).angle (C.encode i b) = (P.site i d).angle b := by
  rcases b with ⟨(_|_),z⟩
  · exact C.site_forward P i d z
  obtain ⟨y,rfl⟩ := (Equiv.addLeft d).surjective z
  have hw := C.site_forward P i d y
  have hc := C.site_order P i d (C.encode i (false,y))
  have hr := P.site_order i d (false,y)
  change (C.site P i d).perm (C.encode i ((P.site i d).perm (false,y))) =
    C.encode i ((P.site i d).perm ((P.site i d).perm (false,y))) ∧
    (C.site P i d).angle (C.encode i ((P.site i d).perm (false,y))) =
      (P.site i d).angle ((P.site i d).perm (false,y))
  rw [← hw.1, hc.1, hr.1]
  refine ⟨rfl, ?_⟩
  apply add_left_cancel (a := (C.site P i d).angle (C.encode i (false,y)))
  rw [hc.2, hw.2, hr.2]

theorem perm_joint (x : G × G) (b : Labels G) :
    (C.joint P x).perm (C.tuple b) = C.tuple ((P.joint x).perm b) :=
  funext fun i => (C.site_both P i (T.read i x) (b i)).1

theorem angle_joint (x : G × G) (b : Labels G) :
    (C.joint P x).angle (C.tuple b) = (P.joint x).angle b := by
  rw [joint, Phases.joint, tensor_angle, tensor_angle]
  exact Finset.sum_congr rfl fun i _ => (C.site_both P i (T.read i x) (b i)).2

theorem fiber_radical (h : T.Compatible) (b : Parameters G)
    (he : C.tuple (T.label b) = C.tuple (T.label (false,0))) : T.total b.2 = 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [T.total_symmetric h, T.total_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hlabel : (C.localModel i).label (T.read i b.2) = (C.localModel i).label (T.read i 0) :=
    congrArg Prod.snd (congrFun he i)
  rw [← (C.localModel i).evaluate, hlabel, (C.localModel i).evaluate, map_zero, map_zero]

end Compression

end Table

end FourGame
