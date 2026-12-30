module

public import FourGame.Quadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Monomial operators as complex linear maps

The local Hilbert space is EuclideanSpace ℂ X, indexed by a finite
basis X. Its operators use a permutation of X and a circle-valued
phase depending on the source basis index. We prove preservation of
the actual complex inner product, and symmetry for involutions.
-/

noncomputable section

namespace FourGame

open scoped InnerProductSpace ComplexConjugate

def cis (a : Angle) : ℂ := a.toCircle

theorem cis_add (a b : Angle) : cis (a+b) = cis a * cis b := by
  rw [cis, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_neg (a : Angle) : cis (-a) = conj (cis a) := by
  rw [cis, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

theorem cis_norm (a : Angle) : ‖cis a‖ = 1 := Circle.norm_coe _

structure Monomial (X : Type*) where
  perm : Equiv.Perm X
  angle : X → Angle

abbrev Space (X : Type*) := EuclideanSpace ℂ X

variable {X : Type*}

def ket [DecidableEq X] (x : X) : Space X := EuclideanSpace.single x 1

theorem ket_apply [DecidableEq X] (x y : X) :
    (ket x).ofLp y = if y = x then 1 else 0 :=
  PiLp.single_apply 2 ℂ x 1 y

namespace Monomial

variable (U : Monomial X)

def IsInvolution : Prop :=
  ∀ x, U.perm (U.perm x) = x ∧ U.angle x + U.angle (U.perm x) = 0


def op : Space X →ₗ[ℂ] Space X where
  toFun v := WithLp.toLp 2 fun y =>
    cis (U.angle (U.perm.symm y)) * v.ofLp (U.perm.symm y)
  map_add' u v := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, mul_add]
  map_smul' c u := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm]

theorem op_apply (v : Space X) (y : X) :
    (U.op v).ofLp y = cis (U.angle (U.perm.symm y)) * v.ofLp (U.perm.symm y) := rfl

theorem op_at_perm (v : Space X) (x : X) :
    (U.op v).ofLp (U.perm x) = cis (U.angle x) * v.ofLp x := by
  rw [op_apply, Equiv.symm_apply_apply]

theorem op_ket [DecidableEq X] (x : X) :
    U.op (ket x) = cis (U.angle x) • ket (U.perm x) := by
  apply PiLp.ext
  intro y
  rw [op_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, ket_apply]
  by_cases he : y = U.perm x
  · subst y
    simp
  simp [U.perm.symm_apply_eq, he]

theorem inner_op [Fintype X] (u v : Space X) : ⟪U.op u, U.op v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  symm
  refine Fintype.sum_equiv U.perm _ _ fun i => ?_
  simp only [U.op_at_perm, RCLike.inner_apply, map_mul]
  rw [mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, cis_norm]
  simp

theorem op_involutive (h : U.IsInvolution) : Function.Involutive U.op := by
  intro v
  apply PiLp.ext
  intro x
  calc
    (U.op (U.op v)).ofLp x =
        (U.op (U.op v)).ofLp (U.perm (U.perm x)) := by rw [(h x).1]
    _ = v.ofLp x := by
      rw [op_at_perm, op_at_perm, ← mul_assoc, ← cis_add, add_comm, (h x).2, cis_zero, one_mul]

theorem op_symmetric [Fintype X] (h : U.IsInvolution) : U.op.IsSymmetric := by
  intro u v
  have he := U.inner_op u (U.op v)
  rw [U.op_involutive h v] at he
  exact he

end Monomial

end FourGame
