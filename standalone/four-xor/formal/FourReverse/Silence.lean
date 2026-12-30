module

public import FourReverse.Core

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

namespace Model

variable (R : Model L s X)

lemma inverse_action {a : Perm X} {t : Angle} (hc : ∀ y, Commute (R.scalar y) a)
    (he : a R.state = R.scalar t R.state) :
    a⁻¹ R.state = R.scalar (-t) R.state := by
  apply a.injective
  rw [← Perm.mul_apply, mul_inv_cancel, move (hc _).symm, he,
    ← Perm.mul_apply, ← R.add, neg_add_cancel, R.zero]

lemma fixes_bracket {a b : Perm X} {t u : Angle}
    (ha : ∀ y, Commute (R.scalar y) a) (hb : ∀ y, Commute (R.scalar y) b)
    (ha' : a R.state = R.scalar t R.state) (hb' : b R.state = R.scalar u R.state) :
    bracket a b R.state = R.state := by
  have h₁ : (a*b) R.state = R.scalar (t+u) R.state := by
    rw [Perm.mul_apply, hb', move (ha _).symm, ha', ← Perm.mul_apply, ← R.add, add_comm]
  have h₂ : (b*a) R.state = R.scalar (t+u) R.state := by
    rw [Perm.mul_apply, ha', move (hb _).symm, hb', ← Perm.mul_apply, ← R.add]
  rw [show bracket a b = (a*b) * (b*a)⁻¹ from by rw [bracket, mul_inv_rev, ← mul_assoc],
    Perm.mul_apply, R.inverse_action (fun y => (hb y).mul_right (ha y)) h₂,
    move ((ha _).mul_right (hb _)).symm, h₁, ← Perm.mul_apply, ← R.add, neg_add_cancel, R.zero]
  rfl

lemma factor_apart (z w t u : Y) : Apart (R.factors z w) (R.factors t u) :=
  fun _ _ h => R.multiplier_apart h _ _ _ _

lemma factor_row (z w t : Y) : Apart (R.factors z w) (R.row t) :=
  fun i j h => (R.at_multiplier i _ _).2 j h _

lemma factor_scalar (z w : Y) (t : Angle) :
    Commute (R.scalar t) (joint (R.factors z w)) :=
  joint_commute fun i => ((R.at_multiplier i _ _).1 t).symm

lemma factor_zero_left (i : I) (y : G) : R.multiplier i 0 y = 1 := by
  simp [multiplier, defect, R.norm]

lemma factor_zero_right (i : I) (x : G) : R.multiplier i x 0 = 1 := by
  simp [multiplier, defect, R.norm]

/-- Two questions provide a defect with at most two active players.
A third question can silence the other active player in the commutator. -/
theorem single_bracket (h : full L) (i : I) (x y t : G) :
    bracket (R.multiplier i x y) (R.V i t) R.state = R.state := by
  have hother : ∀ i : I, ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
      ∀ p, p ≠ i → p = j ∨ p = k ∨ p = l := by decide
  obtain ⟨j,k,l,hj,hk,hl,others⟩ := hother i
  obtain ⟨u,hui,huj⟩ := h i j hj x 0
  obtain ⟨v,hvi,hvk⟩ := h i k hk y 0
  obtain ⟨w,hwi,hwl⟩ := h i l hl t 0
  have he := R.fixes_bracket (R.factor_scalar u v) (R.row_comm w)
    (R.eval_factors u v) (R.eval_row w)
  have ho (p : I) (hp : p ≠ i) : bracket (R.factors u v p) (R.row w p) = 1 := by
    apply bracket_eq_one.mpr
    rcases others p hp with rfl | rfl | rfl
    · simp [factors, huj, R.factor_zero_left]
    · simp [factors, hvk, R.factor_zero_right]
    · simp [row, hwl, R.norm]
  rw [bracket_joint (R.factor_apart _ _ _ _) (R.row_apart w w) (R.factor_row u v w),
    joint_single i ho] at he
  simpa only [factors,row,hui,hvi,hwi] using he

end Model

end FourReverse
