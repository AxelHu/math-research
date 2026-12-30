module

public import OrderedStrategy.PowerLift

@[expose] public section

/-!
# An exact action for the p-th-power target

Complex conjugation negates the ordinary-carry phases. A local
p-th root compensates for the change of representatives. The state
coefficients now have exponent [s], while the output target is exactly
the one defined using [r]^p.
-/

namespace OrderedPhases.Strategy

open Finset

variable {p : ℕ} [Fact p.Prime]

def adjustedStep (a f h c t : ZMod p) : ZMod (p^2) :=
  scale p c - step a f h t

def adjustedOp (a f h c : ZMod p) : Equiv.Perm (ZMod p × ZMod (p^2)) :=
  translate h (adjustedStep a f h c)

theorem adjustedOp_pow_prime (a f h c : ZMod p) : adjustedOp a f h c ^ p = 1 := by
  refine translate_pow_prime _ _ fun t => ?_
  simp only [adjustedStep, sum_sub_distrib, step_sum, sum_const, card_range, sub_zero]
  rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]

variable {I : Type*} [Fintype I]

/-- Simultaneous action on a tensor label and on its coefficient. -/
def assembled (U : I × ZMod p → Equiv.Perm (ZMod p × ZMod (p^2)))
    (x : Label I p × ZMod (p^2)) : Label I p × ZMod (p^2) :=
  (fun j => (U j (x.1 j,0)).1, x.2 + ∑ j, (U j (x.1 j,0)).2)

theorem adjusted_action (f g : I → ZMod p) (c : Label I p) (b : Parameter I p) :
    assembled (fun j => adjustedOp j.2 (f j.1) (high f g j) (c j)) (code b, phase b.1) =
      (code (update f g b), phase (update f g b).1 + scale p ((∑ j, c j) - payoff f g)) := by
  have he := congrArg Prod.snd (joint_state f g b)
  change -phase b.1 + jointStep (low f) (high f g) (code b) =
    -phase (update f g b).1 + scale p (payoff f g) at he
  apply Prod.ext
  · exact code_update f g b
  simp only [assembled, adjustedOp, translate, Equiv.coe_fn_mk, zero_add, adjustedStep, sum_sub_distrib,
    ← map_sum, map_sub]
  change phase b.1 + (scale p (∑ j, c j) - jointStep (low f) (high f g) (code b)) = _
  rw [show jointStep (low f) (high f g) (code b) =
    phase b.1 + (-phase (update f g b).1 + scale p (payoff f g)) by
    rw [← he, add_neg_cancel_left]]
  abel

variable [DecidableEq I]

def powerOp (k : I) (j : I × ZMod p) (f h : ZMod p) :=
  adjustedOp j.2 f h (correction k j f h)

theorem power_action (k : I) (f g : I → ZMod p) (b : Parameter I p) :
    assembled (fun j => powerOp k j (f j.1) (high f g j)) (code b, phase b.1) =
      (code (update f g b), phase (update f g b).1 + scale p (powerPayoff f g)) := by
  rw [power_local_change k]
  exact adjusted_action f g _ b

/-- A single family of local permutations works on every row. -/
theorem Visible.power_strategy [Nonempty I] {X D : Type*}
    {L : I × ZMod p → X → D} {f g : X → I → ZMod p} (h : Visible L f g) :
    Function.Injective (code : Parameter I p → Label I p) ∧
    ∃ U : I × ZMod p → D → Equiv.Perm (ZMod p × ZMod (p^2)),
      (∀ j y, U j y ^ p = 1) ∧
      ∀ x b, assembled (fun j => U j (L j x)) (code b, phase b.1) =
        (code (update (f x) (g x) b),
          phase (update (f x) (g x) b).1 + scale p (powerPayoff (f x) (g x))) := by
  obtain ⟨k⟩ := ‹Nonempty I›
  obtain ⟨u,v,huv⟩ := h
  refine ⟨code_injective, fun j y => powerOp k j (u j y) (v j y),
    fun _ _ => adjustedOp_pow_prime _ _ _ _, fun x b => ?_⟩
  have he : (fun j => powerOp k j (u j (L j x)) (v j (L j x))) =
      (fun j => powerOp k j (f x j.1) (high (f x) (g x) j)) := by
    funext j
    exact congrArg₂ (powerOp k j) (congrFun (huv x).1 j) (congrFun (huv x).2 j)
  rw [he]
  exact power_action k _ _ _

end OrderedPhases.Strategy
