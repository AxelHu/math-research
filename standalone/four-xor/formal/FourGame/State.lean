module

public import FourGame.Strategy

@[expose] public section

/-!
# A normalized eigenstate on the full tensor basis

Both values of the common bit occur with identical coefficients.
Thus the bit registers give a GHZ state tensored with the regular
state encoded by the two original coordinates. The eigenvalue
identity is an equality in an actual complex Euclidean space.
-/

noncomputable section

namespace FourGame

open Finset Monomial
open scoped InnerProductSpace ComplexConjugate

theorem inner_ket {X : Type*} [Fintype X] [DecidableEq X] (x y : X) :
    ⟪ket x, ket y⟫_ℂ = if y = x then 1 else 0 := by
  change ⟪EuclideanSpace.single x (1 : ℂ), ket y⟫_ℂ = _
  rw [EuclideanSpace.inner_single_left, ket_apply, map_one, one_mul]
  simp [eq_comm]

namespace Table.Phases

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {T : Table G} (P : T.Phases)

def term (b : Parameters G) : Space (Labels G) :=
  cis (P.coefficient b) • ket (T.label b)

def vector : Space (Labels G) := ∑ b, P.term b

theorem inner_term (b c : Parameters G) :
    ⟪P.term b, P.term c⟫_ℂ = if c = b then 1 else 0 := by
  rw [term, term, inner_smul_left, inner_smul_right, inner_ket]
  by_cases h : c = b
  · subst c
    simp only [ite_true, mul_one, ← cis_neg, ← cis_add, neg_add_cancel, cis_zero]
  simp [h, T.label_injective.eq_iff]

theorem vector_inner :
    ⟪P.vector, P.vector⟫_ℂ = (Fintype.card (Parameters G) : ℂ) := by
  simp only [vector, sum_inner, inner_sum, inner_term, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem vector_norm_sq :
    ‖P.vector‖ ^ 2 = 2 * (Fintype.card G : ℝ)^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), vector_inner]
  simp [Parameters, Fintype.card_prod, sq]

theorem vector_ne_zero : P.vector ≠ 0 := by
  intro h
  have hn := P.vector_inner
  rw [h, inner_zero_left] at hn
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hn.symm

def state : Space (Labels G) := (‖P.vector‖ : ℂ)⁻¹ • P.vector

theorem state_unit : ‖P.state‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℂ) P.vector_ne_zero

omit [Fintype G] in
theorem op_term (x : G × G) (b : Parameters G) :
    (P.joint x).op (P.term b) = cis (P.target x) • P.term (branchUpdate x b) := by
  rw [term, map_smul, op_ket, smul_smul, ← cis_add, P.term_phase, P.term_label,
    cis_add, mul_smul, term]

theorem op_vector (x : G × G) :
    (P.joint x).op P.vector = cis (P.target x) • P.vector := by
  rw [vector, map_sum, smul_sum]
  exact Fintype.sum_equiv (branchUpdate x) _ _ (P.op_term x)

theorem op_state (x : G × G) :
    (P.joint x).op P.state = cis (P.target x) • P.state := by
  rw [state, map_smul, op_vector, smul_comm]

omit [Fintype G] [DecidableEq G] in
theorem site_involutive (i : Fin 4) (d : G) :
    Function.Involutive (P.site i d).op :=
  op_involutive _ (P.site_order i d)

omit [DecidableEq G] in
theorem site_symmetric (i : Fin 4) (d : G) : (P.site i d).op.IsSymmetric :=
  op_symmetric _ (P.site_order i d)

end Table.Phases

end FourGame
