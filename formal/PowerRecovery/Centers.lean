import PowerRecovery.Spacing

/-! An exact identity between the local loss and the location
of the corresponding node. -/

noncomputable section
namespace PowerRecovery.Grid

variable {n i j : ℕ} {D : ℝ}

theorem L_lower (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) : 128 ≤ L n D := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  unfold L
  nlinarith only [mul_le_mul hp (hn'.trans hD) zero_le_one (by positivity)]

theorem loss_bound (hn : 1 ≤ n) (hj : j ≤ n) :
    0 < loss n j ∧ loss n j ≤ 1/2 := by
  have h := t_pos j
  have h' := t_le hn hj
  unfold loss
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem center_loss (hn : 1 ≤ n) (j : ℕ) (D : ℝ) :
    center n D j * loss n j = 64 * D := by
  have h := t_pos j
  unfold center L loss
  field_simp
  ring

theorem center_lower (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (hj : j ≤ n) :
    128 ≤ center n D j := by
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ center n D j := div_nonneg (by linarith [L_lower hn hD]) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (loss_bound hn hj).2 hp,
    center_loss hn j D,hN,hD]

theorem center_upper (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (j : ℕ) :
    center n D j ≤ 4 * L n D := by
  have hp : 0 ≤ L n D := by linarith [L_lower hn hD]
  have h := t_pos j
  rw [center, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (show 1/4 ≤ t j ^ 2 by nlinarith [t_lower j]) hp]

theorem ideal_eq (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (j i : ℕ) :
    center n D j * ideal j i = |center n D j - center n D i| := by
  have hp : 0 ≤ L n D := by linarith [L_lower hn hD]
  have hi := t_pos i
  have hj := t_pos j
  have e : center n D j - center n D i =
      center n D j * ((t i ^ 2 - t j ^ 2) / t i ^ 2) := by
    unfold center
    field_simp
  rw [e, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (t i)),
    abs_of_nonneg (show 0 ≤ center n D j from div_nonneg hp (sq_nonneg _)), ideal]

end PowerRecovery.Grid
