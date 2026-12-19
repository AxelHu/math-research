import CoordinateLaws.Threshold

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

theorem increment_bound {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} {B : ℝ}
    {k : ℕ} (hk : 0 < k) (hB : amplitude q c (k+1) ≤ B) :
    clipped q c (k + 1) - clipped q c k ≤
      B * (q * log (↑(k + 1 : ℕ)) - q * log k) := by
  set x := q * log (↑(k + 1 : ℕ))
  set y := q * log k
  have hxy : y ≤ x := by
    apply mul_le_mul_of_nonneg_left _ hq
    exact log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
  have hdiff : exp x - exp y ≤ exp x * (x - y) := by linarith [tangent x y]
  rw [clipped_step]
  calc
    _ ≤ ((tail c (k + 1)).card : ℝ) * (exp x * (x - y)) :=
      mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hxy)

theorem clipped_abel {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    {B : ℝ} {k : ℕ} (hk : 0 < k) (hB : ∀ j, 0 < j → j ≤ k → amplitude q c j ≤ B) :
    clipped q c k ≤ B * (1 + q * log k) := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      have h : tail c 1 = univ := by
        ext i
        simp [tail, show 1 ≤ c i from hc i]
      have he : ∀ i, min (c i) 1 = 1 := fun i => min_eq_right (hc i)
      have h₁ := hB 1 (by decide) (le_refl _)
      simpa [clipped, he, amplitude, h] using h₁
    have hk' := Nat.pos_of_ne_zero hz
    have h₁ := ih hk' (fun j hj hle => hB j hj (Nat.le.step hle))
    have h₂ := increment_bound hq hk' (hB _ hk (le_refl _))
    linarith

theorem moment_abel {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    {B : ℝ} {M : ℕ} (hM : 0 < M) (hm : ∀ i, c i ≤ M)
    (hB : ∀ j, 0 < j → j ≤ M → amplitude q c j ≤ B) :
    moment q c ≤ B * (1 + q * log M) := by
  have he : clipped q c M = moment q c := by
    apply sum_congr rfl
    intro i _
    rw [min_eq_left (hm i)]
  rw [← he]
  exact clipped_abel hq hc hM hB

end CoordinateLaws
