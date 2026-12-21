import TrialitySlices.Clifford
import TrialitySlices.CubicGap
import TrialitySlices.Heights

/-!
# Uniform separation of real pairs with arithmetic relative element

The data specify the vector and spin lifts, their Cartan height, and the
cubic character relations from the rational trialitarian lattice. The
real maps A and B themselves do not need to have algebraic entries.
-/

namespace TrialitySlices

variable {V R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R]

/-- The lift of the relative element may differ by a sign from the
arithmetic lift. The two choices of sign are kept separate. -/
structure ArithmeticPair (T : CliffordTrace V R) (P : Roots)
    (C H : ℝ) (A B : V → V) where
  a : R
  b : R
  liftA : ∀ x, T.c (A x) * a = a * T.c x
  liftInvB : ∀ x, b * T.c (B x) = T.c x * b
  spinHeight : ‖a‖ * ‖b‖ ≤ C * H
  z : Cartan
  hyp : HyperbolicCartan z
  eigenHeight : ‖z 0‖ ≤ H
  w : ℂ
  unit : ‖w‖ = 1
  σ : ℂ →+* ℂ
  conjugacy : σ (vectorAtOne z) = halfAtOne w z
  liftSign : ‖T.str (a * b)‖ = ‖posChar z - negChar z‖
  denom : ℂ
  denomNe : denom ≠ 0
  denomBound : ‖denom‖ ≤ C
  X : ℤ
  Y : ℤ
  Z : ℤ
  vectorValue : val P.v X Y Z = denom * vectorChar z
  leftValue : val P.l X Y Z = denom * (w * posChar z)
  rightValue : val P.r X Y Z = denom * (w * negChar z)

namespace ArithmeticPair

variable {T : CliffordTrace V R} {P : Roots} {C H : ℝ} {A B : V → V}
  (U : ArithmeticPair T P C H A B)

theorem different : val P.l U.X U.Y U.Z ≠ val P.r U.X U.Y U.Z := by
  rw [U.leftValue, U.rightValue]
  have hw : U.w ≠ 0 := norm_pos_iff.mp (by rw [U.unit]; exact zero_lt_one)
  exact fun he ↦ distinct_characters U.unit U.hyp.expanding U.hyp.compact U.σ U.conjugacy
    (mul_left_cancel₀ hw (mul_left_cancel₀ U.denomNe he))

theorem trace_difference :
    ‖val P.l U.X U.Y U.Z - val P.r U.X U.Y U.Z‖ =
      ‖U.denom‖ * ‖T.str (U.a * U.b)‖ := by
  rw [U.leftValue, U.rightValue, ← mul_sub, ← mul_sub, norm_mul, norm_mul,
    U.unit, one_mul, U.liftSign]

theorem three_bounds :
    ‖val P.v U.X U.Y U.Z‖ ≤ 16 * C * H ^ 2 ∧
    ‖val P.l U.X U.Y U.Z‖ ≤ 16 * C * H ^ 2 ∧
    ‖val P.r U.X U.Y U.Z‖ ≤ 16 * C * H ^ 2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) U.eigenHeight 2
  have up : ∀ x : ℂ, ‖x‖ ≤ 16 * ‖U.z 0‖ ^ 2 → ‖U.denom * x‖ ≤ 16 * C * H ^ 2 := by
    intro x hx
    rw [norm_mul, mul_comm 16 C, mul_assoc]
    exact mul_le_mul U.denomBound (hx.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
      (norm_nonneg _) ((norm_nonneg _).trans U.denomBound)
  rw [U.vectorValue, U.leftValue, U.rightValue]
  refine ⟨up _ (U.hyp.vector_bound.trans ?_), up _ ?_, up _ ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [norm_mul, U.unit, one_mul]
    exact U.hyp.pos_bound
  · rw [norm_mul, U.unit, one_mul]
    exact U.hyp.neg_bound

theorem before_roth (x : V) :
    2 * ‖T.str (U.a * U.b)‖ * ‖x‖ ≤
      (1 + T.cost) * (C * H) * ‖A x - B x‖ := by
  apply (T.dual_bound U.liftA U.liftInvB x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) U.spinHeight
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg zero_le_one T.cost_nonneg)

end ArithmeticPair

/-- A common positive constant works on the whole family. The exponent is
`2*t+1` where `1+t` is the Roth exponent, so any exponent above three
is available from Roth over the rational ground field. -/
theorem separation (T : CliffordTrace V R) (P : Roots)
    {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) (hf : RothFinite P.θ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : ℝ) (A B : V → V), 1 ≤ H →
      ArithmeticPair T P C H A B → ∀ x, c * ‖x‖ ≤ H ^ (2 * t + 1) * ‖A x - B x‖ := by
  obtain ⟨κ, hκ, hg⟩ := P.gap ht hf (16 * C)
  have hcost := T.cost_nonneg
  have hd : 0 < (1 + T.cost) * C ^ 2 := by positivity
  refine ⟨2 * κ / ((1 + T.cost) * C ^ 2), by positivity, ?_⟩
  intro H A B hH U x
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨hv, hl, hr⟩ := U.three_bounds
  have hgap := hg U.X U.Y U.Z H hH U.different hv hl hr
  rw [U.trace_difference] at hgap
  have hgap' : κ ≤ C * ‖T.str (U.a * U.b)‖ * H ^ (2 * t) :=
    hgap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right U.denomBound (norm_nonneg _)) (by positivity))
  rw [div_mul_eq_mul_div₀, div_le_iff₀ hd, Real.rpow_add_one hH'.ne']
  calc
    _ ≤ 2 * (C * ‖T.str (U.a * U.b)‖ * H ^ (2 * t)) * ‖x‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap' (by norm_num))
        (norm_nonneg _)
    _ = C * H ^ (2 * t) * (2 * ‖T.str (U.a * U.b)‖ * ‖x‖) := by ring
    _ ≤ C * H ^ (2 * t) * ((1 + T.cost) * (C * H) * ‖A x - B x‖) :=
      mul_le_mul_of_nonneg_left (U.before_roth x) (by positivity)
    _ = _ := by ring

end TrialitySlices
