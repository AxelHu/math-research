import RotatingProducts.Witness

/-! Descending elimination at a single singular-value gap. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
  {s : Fin n → ℝ} {C D : ℝ} {S R : Fin n → Fin n → 𝕜}
  {k : Fin n} {w : ArrayOf 𝕜 n k.val}

/-- Normalize the contraction bound by the last scale above the gap. -/
theorem Witness.contracted (hw : Witness s C R k w) (inv : LeftInverse S R)
    (pos : ∀ i, 0 < s i) (anti : Antitone s) (hc : 0 ≤ C)
    (hS : ∀ i j, ‖S i j‖ ≤ C) (j : Fin n) (I : Row n k.val) :
    ‖∑ a, R j a * w a I‖ * s k ≤ ((n : ℝ) ^ k.val * (C ^ k.val * C)) * s j := by
  rw [mul_assoc, mul_assoc (C ^ k.val)]
  exact contract_norm inv hc hS w j I (pos k).le (hw.changed.row pos anti hc j)

/-- The terms from later columns cost at most n times the existing
entry bound, after multiplying by the common scale. -/
theorem Witness.remainder (hw : Witness s C R k w)
    (pos : ∀ i, 0 < s i) (anti : Antitone s) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (i j : Fin n) (I : Row n k.val)
    (hz : ∀ a, a ≤ k → a ≠ i → w a I = 0)
    (tail : ∀ a, k < a → ‖R j a‖ * s a ≤ D * s j) :
    ‖∑ a ∈ univ.erase i, R j a * w a I‖ * s k ≤ (n : ℝ) * (C * D) * s j := by
  have hsj := pos j
  calc
    _ ≤ (∑ a ∈ univ.erase i, ‖R j a * w a I‖) * s k :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pos k).le
    _ ≤ ∑ _a ∈ univ.erase i, C * D * s j := by
      rw [sum_mul]
      refine sum_le_sum ?_
      intro a ha
      by_cases hak : a ≤ k
      · rw [hz a hak (mem_erase.mp ha).1, mul_zero, norm_zero, zero_mul]
        exact mul_nonneg (mul_nonneg hc hd) hsj.le
      rw [norm_mul, mul_assoc]
      calc
        _ ≤ ‖R j a‖ * (C * s a) :=
          mul_le_mul_of_nonneg_left (hw.original.row pos anti hc _ _) (norm_nonneg _)
        _ = C * (‖R j a‖ * s a) := mul_left_comm _ _ _
        _ ≤ C * (D * s j) := mul_le_mul_of_nonneg_left (tail _ (lt_of_not_ge hak)) hc
        _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc (n : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hc hd) hsj.le)
      exact_mod_cast (show (univ.erase i).card ≤ n by
        simp)

/-- One step of elimination. A single witness at k suffices to bound
every column through k in terms of the columns after k. -/
theorem Witness.step (hw : Witness s C R k w) (inv : LeftInverse S R)
    (pos : ∀ i, 0 < s i) (anti : Antitone s) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hS : ∀ i j, ‖S i j‖ ≤ C) (gap : Gap s C k)
    (i j : Fin n) (hi : i ≤ k)
    (tail : ∀ a, k < a → ‖R j a‖ * s a ≤ D * s j) :
    ‖R j i‖ * s k ≤ ((n : ℝ) ^ k.val * (C ^ k.val * C) + (n : ℝ) * (C * D)) * s j := by
  obtain ⟨I, hI, hz⟩ := hw.isolate pos anti hc gap hi
  let v (a : Fin n) := R j a * w a I
  have eq : v i = (∑ a, v a) - ∑ a ∈ univ.erase i, v a := by
    rw [← sum_erase_add _ v (mem_univ i), add_sub_cancel_left]
  calc
    _ ≤ ‖v i‖ * s k := by
      apply mul_le_mul_of_nonneg_right _ (pos k).le
      unfold v
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) hI
    _ ≤ (‖∑ a, v a‖ + ‖∑ a ∈ univ.erase i, v a‖) * s k := by
      rw [eq]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pos k).le
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (hw.contracted inv pos anti hc hS j I)
        (hw.remainder pos anti hc hd i j I hz tail)

end RotatingProducts
