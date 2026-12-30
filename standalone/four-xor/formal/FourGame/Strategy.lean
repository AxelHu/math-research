module

public import FourGame.Normalize
public import FourGame.Tensor

@[expose] public section

/-!
# The twisted regular strategy

A question d acts on a local basis label h by left translation.
The phase is the sum of a local scalar correction and the pairing
between d and h. Controlling this action by a shared bit makes
each local operation an involution. Both branches of the joint
state acquire the same sign because the target has order two.
-/

noncomputable section

namespace FourGame

open Finset Monomial

variable {G : Type*} [AddCommGroup G]

abbrev Parameters (G : Type*) := Bool × (G × G)

abbrev Labels (G : Type*) := Fin 4 → Bool × G

def branchUpdate (x : G × G) : Equiv.Perm (Parameters G) :=
  (Monomial.control ⟨Equiv.addLeft x, fun _ => 0⟩).perm

theorem update_false (x y : G × G) :
    branchUpdate x (false,y) = (true,x+y) := rfl

theorem update_true (x y : G × G) :
    branchUpdate x (true,y) = (false,-x+y) := by
  rfl

namespace Table

variable (T : Table G)

def label (b : Parameters G) : Labels G := fun i => (b.1,T.read i b.2)

theorem label_injective : Function.Injective T.label := by
  intro b c h
  exact Prod.ext (congrArg (fun p : Bool × G => p.1) (congrFun h 0))
    (T.read_injective (funext fun i => congrArg (fun p : Bool × G => p.2) (congrFun h i)))

namespace Phases

variable {T : Table G} (P : T.Phases)

def regular (i : Fin 4) (d : G) : Monomial G where
  perm := Equiv.addLeft d
  angle h := P.a i d + T.mult i d h

def site (i : Fin 4) (d : G) : Monomial (Bool × G) := (P.regular i d).control

def joint (x : G × G) : Monomial (Labels G) :=
  tensor fun i => P.site i (T.read i x)

def coefficient (b : Parameters G) : Angle := -P.q b.2

theorem site_order (i : Fin 4) (d : G) : (P.site i d).IsInvolution :=
  control_involution _

theorem joint_order (x : G × G) : (P.joint x).IsInvolution :=
  tensor_involution _ fun i => P.site_order i _

theorem regular_multiplier (i : Fin 4) (d e h : G) :
    (P.regular i d).angle (e+h) - (P.regular i d).angle h = T.mult i d e := by
  simp only [regular, map_add]
  abel

theorem forward_label (x y : G × G) :
    (P.joint x).perm (T.label (false,y)) = T.label (true,x+y) := by
  funext i
  change (true,T.read i x + T.read i y) = (true,T.read i (x+y))
  rw [map_add]

theorem forward_phase (x y : G × G) :
    -P.q y + (P.joint x).angle (T.label (false,y)) = P.target x + -P.q (x+y) := by
  change -P.q y + (∑ i, (P.a i (T.read i x) + T.mult i (T.read i x) (T.read i y))) =
    P.q x + (∑ i, P.a i (T.read i x)) + -P.q (x+y)
  rw [sum_add_distrib, ← T.total_apply,
    show T.total x y = P.q x + P.q y - P.q (x+y) by rw [P.law, add_sub_cancel_left]]
  abel

theorem backward_label (x y : G × G) :
    (P.joint x).perm (T.label (true,x+y)) = T.label (false,y) := by
  rw [← P.forward_label x y]
  exact (P.joint_order x _).1

theorem backward_phase (x y : G × G) :
    -P.q (x+y) + (P.joint x).angle (T.label (true,x+y)) = P.target x + -P.q y := by
  have hp := (P.joint_order x (T.label (false,y))).2
  rw [P.forward_label] at hp
  rw [← neg_eq_of_add_eq_zero_right hp]
  have hf := P.forward_phase x y
  rw [show (P.joint x).angle (T.label (false,y)) =
      P.target x + -P.q (x+y) - -P.q y from by rw [← hf, add_sub_cancel_left]]
  conv_rhs => rw [← P.target_neg x]
  abel

/-- The updating permutation changes the common bit and translates
the parameter in the correct direction for that bit. -/
theorem term_label (x : G × G) (b : Parameters G) :
    (P.joint x).perm (T.label b) = T.label (branchUpdate x b) := by
  rcases b with ⟨(_|_),y⟩
  · exact P.forward_label x y
  obtain ⟨z,rfl⟩ := (Equiv.addLeft x).surjective y
  change (P.joint x).perm (T.label (true,x+z)) = T.label (branchUpdate x (true,x+z))
  rw [P.backward_label, update_true, neg_add_cancel_left]

theorem term_phase (x : G × G) (b : Parameters G) :
    P.coefficient b + (P.joint x).angle (T.label b) =
      P.target x + P.coefficient (branchUpdate x b) := by
  rcases b with ⟨(_|_),y⟩
  · exact P.forward_phase x y
  obtain ⟨z,rfl⟩ := (Equiv.addLeft x).surjective y
  change -P.q (x+z) + (P.joint x).angle (T.label (true,x+z)) =
    P.target x + P.coefficient (branchUpdate x (true,x+z))
  rw [update_true, neg_add_cancel_left]
  exact P.backward_phase x z

end Phases

end Table

end FourGame
