import DependentRotations.WeakSmallGap

/-!
# A quadratic remainder for integer powers of an isometry
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

def displacement (x : K) := rotationOp ρ x - 1

theorem displacement_norm (x : K) : ‖displacement ρ x‖ = rotationDist ρ x 1 := by
  rw [rotationDist,rotationOp_one,displacement]

theorem displacement_sub (x y : K) :
    ‖displacement ρ x - displacement ρ y‖ = rotationDist ρ x y := by
  rw [displacement,displacement,sub_sub_sub_cancel_right,rotationDist]

theorem displacement_one : displacement ρ 1 = 0 := by
  rw [displacement,rotationOp_one,sub_self]

theorem displacement_mul (x y : K) :
    displacement ρ (x*y) = displacement ρ x + displacement ρ y +
      displacement ρ x * displacement ρ y := by
  simp only [displacement,rotationOp_mul,sub_mul,mul_sub,mul_one,one_mul]
  abel

theorem displacement_pow_le (x : K) (k : ℕ) :
    ‖displacement ρ (x^k)‖ ≤ k * ‖displacement ρ x‖ := by
  simp only [displacement_norm]
  induction k with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul,(rotation_bracket_distance ρ).diag]
  | succ k ih =>
    have h := (rotation_bracket_distance ρ).mul_le (x^k) 1 x 1
    rw [one_mul] at h
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact h.trans (add_le_add ih le_rfl)

theorem displacement_power_error (x : K) (k : ℕ) :
    ‖displacement ρ (x^k) - (k:ℝ) • displacement ρ x‖ ≤
      ((k:ℝ) * ‖displacement ρ x‖)^2 := by
  induction k with
  | zero => simp [displacement_one]
  | succ k ih =>
    have he : displacement ρ (x^(k+1)) - ((k+1:ℕ):ℝ) • displacement ρ x =
        (displacement ρ (x^k) - (k:ℝ) • displacement ρ x) +
        displacement ρ (x^k) * displacement ρ x := by
      rw [pow_succ,displacement_mul,Nat.cast_succ,add_smul,one_smul]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    have hm := (norm_mul_le (displacement ρ (x^k)) (displacement ρ x)).trans
      (mul_le_mul_of_nonneg_right (displacement_pow_le ρ x k) (norm_nonneg _))
    apply (add_le_add ih hm).trans
    rw [Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg ‖displacement ρ x‖)]

end DependentRotations.Mixing
