import HolomorphicOverlaps.PlaneCard

/-!
# Charging the prefix count at its own length

The initial precision is an absolute constant. All lengths, including
a very long single prescribed block, are paid at the outgoing scale.
-/

noncomputable section
namespace HolomorphicOverlaps.History

variable {B T a : ℝ} {W t C d N A : ℕ}

lemma letters_bits (hW : 0 < W) (hB : (2:ℝ) ≤ B) (hT : (C:ℝ)*W ≤ T) :
    C * (t+1) ≤ bits W (B^t*T) := by
  have ht : 0 ≤ T := (show 0 ≤ (C:ℝ)*W by positivity).trans hT
  have h₂ : t+1 ≤ (2:ℕ)^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ]; omega
  rw [mul_comm]
  exact (Nat.mul_le_mul h₂ (bits_lower hW hT)).trans
    (bits_advance hW ht (show ((2 : ℕ):ℝ) ≤ B by simpa using hB) rfl)

lemma letters_budget (ha : 1 ≤ a) (hA : a*A ≤ (2:ℝ)^C) (hv : N ≤ A^t) (hd : d ≤ t)
    (hk : C * (t+1) ≤ bits W (B^t*T)) :
    a^d * N ≤ (2:ℝ)^(bits W (B^t*T)) := by
  calc
    _ ≤ a^t * (A : ℝ)^t := by
      exact mul_le_mul (pow_le_pow_right₀ ha hd) (by exact_mod_cast hv)
        (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans ha) _)
    _ = (a * A)^t := (mul_pow _ _ _).symm
    _ ≤ ((2:ℝ)^C)^t := pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans ha) (Nat.cast_nonneg _)) hA _
    _ = (2:ℝ)^(C*t) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ (Nat.le_succ t)).trans hk)

end HolomorphicOverlaps.History
