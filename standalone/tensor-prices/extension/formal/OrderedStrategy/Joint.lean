module

public import OrderedStrategy.Target
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The joint action on the shared state

A term records a tensor basis label and the exponent of its coefficient.
The state has one term for each parameter pair, all with equal modulus.
The joint action reindexes the parameters and adds the same phase to
every term. The action itself is a function of the local questions.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {I : Type*}

abbrev Label (I : Type*) (p : ℕ) := (I × ZMod p) → ZMod p

abbrev Parameter (I : Type*) (p : ℕ) := ZMod p × (I → ZMod p)

def code (b : Parameter I p) : Label I p := fun j => b.2 j.1 + j.2 * b.1

theorem code_injective [Nonempty I] :
    Function.Injective (code : Parameter I p → Label I p) := by
  rintro ⟨s,z⟩ ⟨s',z'⟩ he
  have hz : z = z' := by
    funext i
    simpa [code] using congrFun he (i,0)
  subst z'
  obtain ⟨i⟩ := ‹Nonempty I›
  have hs : s = s' := by simpa [code] using congrFun he (i,1)
  exact Prod.ext hs rfl

def stateTerm (b : Parameter I p) : Label I p × ZMod (p^2) :=
  (code b, -phase b.1)

/-- Apply the same global phase to a term of the shared state. -/
def shiftedTerm (c : ZMod p) (b : Parameter I p) : Label I p × ZMod (p^2) :=
  (code b, -phase b.1 + scale p c)

def low (f : I → ZMod p) : Label I p := fun j => f j.1

variable [Fintype I]

def jointStep (u v t : Label I p) : ZMod (p^2) :=
  ∑ j, step j.2 (u j) (v j) (t j)

/-- Joint operation when the tuple of input low and high digits is (u,v). -/
def joint (u v : Label I p) : Equiv.Perm (Label I p × ZMod (p^2)) where
  toFun x := (x.1 + v, x.2 + jointStep u v x.1)
  invFun y := (y.1 - v, y.2 - jointStep u v (y.1 - v))
  left_inv x := by simp
  right_inv y := by simp

theorem joint_as_local (u v t : Label I p) (e : ZMod (p^2)) :
    joint u v (t,e) =
      (fun j => (localOp j.2 (u j) (v j) (t j,0)).1,
        e + ∑ j, (localOp j.2 (u j) (v j) (t j,0)).2) := by
  simp only [joint, Equiv.coe_fn_mk, jointStep, localOp, translate, zero_add]
  rfl

/-- The action on the parameters is a permutation, independent of the phases. -/
def update (f g : I → ZMod p) : Equiv.Perm (Parameter I p) :=
  Equiv.addRight (total f,g)

theorem code_update (f g : I → ZMod p) (b : Parameter I p) :
    code b + high f g = code (update f g b) := by
  funext j
  change (b.2 j.1+j.2*b.1)+(g j.1+j.2*total f) =
    (b.2 j.1+g j.1)+j.2*(b.1+total f)
  rw [mul_add, add_add_add_comm]

theorem joint_step_code (f g : I → ZMod p) (b : Parameter I p) :
    jointStep (low f) (high f g) (code b) =
      scale p (carry (total f) b.1 : ZMod p) -
      ∑ j : I × ZMod p, phase (offset j.2 (f j.1) (high f g j)) := by
  simp only [jointStep, step, sum_sub_distrib, low]
  rw [← map_sum, split_carry f g b.2 (total f) b.1 rfl]
  rfl

/-- Each term is mapped to the term with updated parameters, multiplied
by the p-th root of unity indexed by the target. -/
theorem joint_state (f g : I → ZMod p) (b : Parameter I p) :
    joint (low f) (high f g) (stateTerm b) =
      shiftedTerm (payoff f g) (update f g b) := by
  change (code b + high f g, -phase b.1 + jointStep (low f) (high f g) (code b)) =
    (code (update f g b), -phase (b.1+total f) + scale p (payoff f g))
  rw [code_update, joint_step_code, payoff_phase, add_comm b.1,
    show scale p (carry (total f) b.1 : ZMod p) =
       phase (total f) + phase b.1 - phase (total f+b.1) by
       rw [phase_carry, add_sub_cancel_left]]
  congr 1
  abel

end OrderedPhases.Strategy
