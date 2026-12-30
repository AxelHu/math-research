module

public import OrderedStrategy.Joint
public import OrderedPhases.Incidence

@[expose] public section

/-!
# Visible digits and the value of the target on arbitrary relations

The global low and high digits can depend arbitrarily on a question row.
Only the displayed pair for player j must be recoverable from that
player's letter. The integer offsets are therefore local, so the signed
sum of the target on a balanced vector is determined by its digit mass.
-/

namespace OrderedPhases.Strategy

open Finset

variable {p : ℕ} [Fact p.Prime] {I X D : Type*} [Fintype I]

/-- Each site can read the two digits it requires using just its letter. -/
def Visible (L : I × ZMod p → X → D) (f g : X → I → ZMod p) : Prop :=
  ∃ u v : I × ZMod p → D → ZMod p, ∀ x,
    (fun j => u j (L j x)) = low (f x) ∧
    (fun j => v j (L j x)) = high (f x) (g x)

/-- A certificate for the fixed monomial construction. The local operations
have p-th power one, the state has distinct tensor labels and the joint
action is a reindexing with the required p-th root phase. -/
def Realizes (L : I × ZMod p → X → D) (q : X → ZMod p) : Prop :=
  (∀ a f h : ZMod p, localOp a f h ^ p = 1) ∧
  Function.Injective (code : Parameter I p → Label I p) ∧
  ∃ (u v : I × ZMod p → D → ZMod p) (σ : X → Equiv.Perm (Parameter I p)),
    ∀ x b, joint (fun j => u j (L j x)) (fun j => v j (L j x)) (stateTerm b) =
      shiftedTerm (q x) (σ x b)

variable {L : I × ZMod p → X → D} {f g : X → I → ZMod p}

theorem Visible.realizes [Nonempty I] (h : Visible L f g) :
    Realizes L (fun x => payoff (f x) (g x)) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨localOp_pow_prime, code_injective, u, v, (fun x => update (f x) (g x)), ?_⟩
  intro x b
  rw [(h x).1, (h x).2]
  exact joint_state _ _ _

theorem Visible.local_offset (h : Visible L f g) :
    Local L (fun x => totalOffset (f x) (g x)) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨fun j y => ((offset j.2 (u j y) (v j y)).val : ℤ), fun x => ?_⟩
  refine sum_congr rfl fun j _ => ?_
  have hu : u j (L j x) = f x j.1 := congrFun (h x).1 j
  have hv : v j (L j x) = high (f x) (g x) j := congrFun (h x).2 j
  simp only [hu, hv]

variable [Fintype X] [Fintype D] [DecidableEq D]

/-- The forward implication from locality to vanishing on relations
requires no divisibility assumption on the coefficient group. -/
theorem local_vanishes {A J : Type*} [AddCommGroup A] [Fintype J]
    {L : J → X → D} {n : X → ℤ} {q : X → A}
    (hq : Local L q) (hn : n ∈ relations L) : eval q n = 0 := by
  obtain ⟨h,hh⟩ := hq
  change eval (incidence L) n = 0 at hn
  simp only [eval_apply, hh, smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hj : ∑ x, n x • incidence L x j = 0 := by
    simpa only [eval_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hn j
  have he := congrArg (eval (h j)) hj
  simpa only [map_sum, map_zsmul, map_zero, incidence, eval_single] using he

theorem Visible.payoff_mass (h : Visible L f g) {n : X → ℤ} (hn : n ∈ relations L) :
    (p : ℤ) * (∑ x, n x * payoffInt (f x) (g x)) =
      ∑ x, n x * ((total (f x)).val : ℤ) := by
  have he := local_vanishes h.local_offset hn
  simp only [eval_apply, zsmul_eq_mul, Int.cast_id] at he
  rw [mul_sum]
  simp only [mul_left_comm (p : ℤ), payoff_spec, mul_sub, sum_sub_distrib, he, sub_zero]

theorem Visible.payoff_on_relations (h : Visible L f g) {n : X → ℤ} (hn : n ∈ relations L) :
    eval (fun x => payoff (f x) (g x)) n =
      (((∑ x, n x * ((total (f x)).val : ℤ)) / (p : ℤ) : ℤ) : ZMod p) := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← h.payoff_mass hn, Int.mul_ediv_cancel_left _ hp]
  simp only [eval_apply, zsmul_eq_mul, payoff, Int.cast_sum, Int.cast_mul]

end OrderedPhases.Strategy
