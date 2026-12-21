import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# A mixed supertrace formula

The real linear map `J` changes the sign of the time coordinate in the
Lorentz model. The ring `R` is the ring of endomorphisms of the full complex
spin module, regarded as a normed real algebra. The proof works without
specifying a basis, dimension, or a particular model of these spaces.
-/

namespace TrialitySlices

open scoped RealInnerProductSpace

variable {V R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R]

/-- Algebraic and analytic inputs for a graded Clifford representation.
The functional `tr` is the ordinary cyclic trace. -/
structure CliffordTrace (V R : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedRing R] [NormedAlgebra ℝ R] where
  J : V ≃ₗᵢ[ℝ] V
  c : V →L[ℝ] R
  grade : R
  tr : R →L[ℝ] ℂ
  cyclic : ∀ r s, tr (r * s) = tr (s * r)
  odd : ∀ x, c x * grade = -(grade * c x)
  anticommutator : ∀ x y, c x * c y + c y * c x = (2 * ⟪J x, y⟫) • (1 : R)

namespace CliffordTrace

variable (T : CliffordTrace V R)

/-- Supertrace as the trace of the grading operator times the argument. -/
noncomputable def str (r : R) : ℂ := T.tr (T.grade * r)

theorem move_last (r : R) (x : V) :
    T.str (r * T.c x) = -T.str (T.c x * r) := by
  unfold str
  rw [← mul_assoc, T.cyclic, ← mul_assoc, T.odd x, neg_mul, map_neg, mul_assoc]

/-- Here `a` lifts `A`, while `b` lifts the inverse of `B`.
The maps need only satisfy the two displayed intertwining laws. -/
theorem mixed_supertrace {A B : V → V} {a b : R}
    (ha : ∀ x, T.c (A x) * a = a * T.c x)
    (hb : ∀ x, b * T.c (B x) = T.c x * b) (x y : V) :
    T.str (a * T.c y * b * T.c (A x - B x)) =
      -((2 * ⟪T.J x, y⟫) • T.str (a * b)) := by
  have first : T.str (a * T.c y * b * T.c (A x)) =
      -T.str (a * (T.c x * T.c y) * b) := by
    rw [T.move_last, ← mul_assoc, ← mul_assoc, ha, mul_assoc a]
  have second : T.str (a * T.c y * b * T.c (B x)) =
      T.str (a * (T.c y * T.c x) * b) := by
    rw [mul_assoc (a * T.c y) b, hb, ← mul_assoc, mul_assoc a]
  have sub : ∀ r s, T.str (r - s) = T.str r - T.str s := by
    intro r s
    rw [str, mul_sub, map_sub]
    rfl
  rw [map_sub, mul_sub, sub, first, second, neg_sub_left, add_comm]
  unfold str
  rw [← map_add, ← mul_add, ← add_mul, ← mul_add, T.anticommutator, mul_smul_comm,
    mul_one, smul_mul_assoc, mul_smul_comm, map_smul]

/-- The operator norm cost of the two Clifford factors and the trace. -/
noncomputable def cost : ℝ := ‖T.tr‖ * ‖T.grade‖ * ‖T.c‖ ^ 2

theorem cost_nonneg : 0 ≤ T.cost := by
  unfold cost
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)

theorem norm_mixed_le (a b : R) (y z : V) :
    ‖T.str (a * T.c y * b * T.c z)‖ ≤
      T.cost * ‖a‖ * ‖b‖ * ‖z‖ * ‖y‖ := by
  unfold str cost
  have h₁ : ‖a * T.c y‖ ≤ ‖a‖ * (‖T.c‖ * ‖y‖) :=
    (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (T.c.le_opNorm y) (norm_nonneg _))
  have h₂ := (norm_mul_le (a * T.c y) b).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have h₃ := (norm_mul_le (a * T.c y * b) (T.c z)).trans
    (mul_le_mul h₂ (T.c.le_opNorm z) (norm_nonneg _) ((norm_nonneg _).trans h₂))
  apply (T.tr.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h₃ (norm_nonneg T.grade))) (norm_nonneg T.tr)).trans
  exact le_of_eq (by ring)

/-- The singular value estimate prior to arithmetic height bounds.
Only the product of the two spin norms occurs. -/
theorem dual_bound {A B : V → V} {a b : R}
    (ha : ∀ x, T.c (A x) * a = a * T.c x)
    (hb : ∀ x, b * T.c (B x) = T.c x * b) (x : V) :
    2 * ‖T.str (a * b)‖ * ‖x‖ ≤
      T.cost * ‖a‖ * ‖b‖ * ‖A x - B x‖ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg T.cost_nonneg (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)
  have h := T.norm_mixed_le a b (T.J x) (A x - B x)
  rw [T.mixed_supertrace ha hb, real_inner_self_eq_norm_sq, norm_neg,
    T.J.norm_map, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ 2 * ‖x‖ ^ 2 by positivity)] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  exact (le_of_eq (by ring)).trans h

end CliffordTrace

end TrialitySlices
