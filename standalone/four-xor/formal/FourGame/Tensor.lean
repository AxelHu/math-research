module

public import FourGame.Monomial

@[expose] public section

/-!
# Controlled operations and tensor products

The zero branch applies the local operator. The one branch applies
its inverse. In the tensor basis indexed by tuples we verify that the
joint linear map has precisely the product of the local matrix entries.
-/

noncomputable section

namespace FourGame.Monomial

open Finset

variable {X I : Type*} (U : Monomial X)

def inverse : Monomial X where
  perm := U.perm.symm
  angle y := -U.angle (U.perm.symm y)

theorem inverse_op (v : Space X) : U.inverse.op (U.op v) = v := by
  apply PiLp.ext
  intro x
  change cis (-U.angle (U.perm.symm (U.perm x))) * (U.op v).ofLp (U.perm x) = _
  rw [Equiv.symm_apply_apply, U.op_at_perm, ← mul_assoc, ← cis_add, neg_add_cancel,
    cis_zero, one_mul]

theorem op_inverse (v : Space X) : U.op (U.inverse.op v) = v := by
  apply PiLp.ext
  intro y
  rw [op_apply]
  change cis (U.angle (U.perm.symm y)) *
    (cis (-U.angle (U.perm.symm (U.perm (U.perm.symm y)))) * v.ofLp (U.perm (U.perm.symm y))) = _
  rw [Equiv.apply_symm_apply, ← mul_assoc, ← cis_add, add_neg_cancel, cis_zero, one_mul]

def swapBranches : Bool × X → Bool × X
  | (false,x) => (true,U.perm x)
  | (true,y) => (false,U.perm.symm y)

theorem swap_involutive : Function.Involutive U.swapBranches := by
  rintro ⟨(_|_),x⟩ <;> simp [swapBranches]

def control : Monomial (Bool × X) where
  perm := ⟨U.swapBranches, U.swapBranches, U.swap_involutive, U.swap_involutive⟩
  angle
    | (false,x) => U.angle x
    | (true,y) => U.inverse.angle y

theorem control_involution : U.control.IsInvolution := by
  rintro ⟨(_|_),x⟩
  · exact ⟨U.swap_involutive (false,x), by
      change U.angle x + -U.angle (U.perm.symm (U.perm x)) = 0
      rw [Equiv.symm_apply_apply, add_neg_cancel]⟩
  exact ⟨U.swap_involutive (true,x), neg_add_cancel (U.angle (U.perm.symm x))⟩

theorem control_false [DecidableEq X] (x : X) :
    U.control.op (ket (false,x)) = cis (U.angle x) • ket (true,U.perm x) :=
  U.control.op_ket _

theorem control_true [DecidableEq X] (y : X) :
    U.control.op (ket (true,y)) = cis (U.inverse.angle y) • ket (false,U.inverse.perm y) :=
  U.control.op_ket _

variable [Fintype I] (A : I → Monomial X)

def tensor : Monomial (I → X) where
  perm := Equiv.piCongrRight fun i => (A i).perm
  angle x := ∑ i, (A i).angle (x i)

theorem tensor_perm (x : I → X) :
    (tensor A).perm x = fun i => (A i).perm (x i) := rfl

theorem tensor_angle (x : I → X) :
    (tensor A).angle x = ∑ i, (A i).angle (x i) := rfl

theorem tensor_involution (h : ∀ i, (A i).IsInvolution) : (tensor A).IsInvolution := by
  intro x
  constructor
  · exact funext fun i => (h i (x i)).1
  rw [tensor_angle, tensor_angle, ← sum_add_distrib]
  exact sum_eq_zero fun i _ => (h i (x i)).2

theorem tensor_phase (x : I → X) :
    cis ((tensor A).angle x) = ∏ i, cis ((A i).angle (x i)) := by
  rw [tensor_angle, cis, FourCircle.exp_sum]
  exact map_prod Circle.coeHom _ _

/-- Matrix coefficients of the assembled operator in the tensor basis. -/
theorem tensor_entries [DecidableEq I] [DecidableEq X] (x y : I → X) :
    ((tensor A).op (ket x)).ofLp y = ∏ i, ((A i).op (ket (x i))).ofLp (y i) := by
  simp only [op_ket, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : y = (tensor A).perm x
  · subst y
    simp only [tensor_perm, ite_true, mul_one]
    exact tensor_phase _ _
  have hn : ¬∀ i, y i = (A i).perm (x i) := mt funext h
  obtain ⟨i,hi⟩ := not_forall.mp hn
  rw [ite_eq_right h, mul_zero]
  exact (prod_eq_zero (mem_univ i) (by rw [ite_eq_right hi, mul_zero])).symm

end FourGame.Monomial
