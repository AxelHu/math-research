import TrigonometricGaps.Grid

/-!
# The complete rotated grid and the retained nodes

All phases use Exchange.wave, in radians and with positive sign. The full
geometric sum is computed before truncation to the support of the weights.
-/

noncomputable section

open Real TrigonometricGaps.Exchange

namespace TrigonometricGaps.Grid

/-- Powers of the unit frequency give the positive integer frequencies. -/
theorem wave_nat_eq_pow (n : ℕ) (x : ℝ) :
    wave n x = wave 1 x ^ n := by
  unfold wave pole
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private def stepRoot (N k : ℕ) : ℂ := wave 1 (2 * π / len N k)

private theorem stepRoot_pow (N k n : ℕ) :
    stepRoot N k ^ n =
      Complex.exp (((n * (2 * π) / len N k : ℝ) : ℂ) * Complex.I) := by
  unfold stepRoot wave pole
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem stepRoot_period (N k : ℕ) : stepRoot N k ^ len N k = 1 := by
  have hL : (len N k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (len_pos N k)).ne'
  rw [stepRoot_pow, mul_div_cancel_left₀ _ hL]
  push_cast
  exact Complex.exp_two_pi_mul_I

private theorem cosine_lt_one {x : ℝ} (hx : 0 < x) (hu : x < 2 * π) :
    cos x < 1 := by
  rcases le_or_gt x π with h | h
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h hx
  · have ht : 0 < 2 * π - x := sub_pos.mpr hu
    have hy : 2 * π - x ≤ π := by linarith
    simpa only [Real.cos_two_pi_sub, Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hy ht

private theorem stepRoot_nontrivial {N k n : ℕ} (hn : 0 < n) (hu : n < len N k) :
    stepRoot N k ^ n ≠ 1 := by
  have hL : (0 : ℝ) < len N k := Nat.cast_pos.mpr (len_pos N k)
  have h₀ : 0 < (n : ℝ) * (2 * π) / len N k := by positivity
  have h₁ : (n : ℝ) * (2 * π) / len N k < 2 * π := by
    rw [div_lt_iff₀ hL, mul_comm (2 * π)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hu) (by positivity)
  rw [stepRoot_pow]
  intro h
  have he := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at he
  exact (cosine_lt_one h₀ h₁).ne he

private theorem wave_node_geom (N k n l : ℕ) :
    wave n (node N k l) = wave n (-radius N k) * (stepRoot N k ^ n) ^ l := by
  rw [stepRoot_pow, ← Complex.exp_nat_mul]
  unfold node wave pole
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Discrete orthogonality on all L nodes for every nonzero residue n < L. -/
theorem full_grid_zero {N k n : ℕ} (hn : 0 < n) (hu : n < len N k) :
    ∑ l ∈ Finset.range (len N k), wave n (node N k l) = 0 := by
  have hp : (stepRoot N k ^ n) ^ len N k = 1 := by
    rw [← pow_mul, Nat.mul_comm n, pow_mul, stepRoot_period, one_pow]
  have hs : ∑ l ∈ Finset.range (len N k), (stepRoot N k ^ n) ^ l = 0 := by
    have he := geom_sum_mul (stepRoot N k ^ n) (len N k)
    rw [hp, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right
      (sub_ne_zero.mpr (stepRoot_nontrivial hn hu))
  simp_rw [wave_node_geom]
  rw [← Finset.mul_sum, hs, mul_zero]

private theorem stepRoot_separates {N k i j : ℕ} (hi : i < j) (hj : j < len N k) :
    stepRoot N k ^ i ≠ stepRoot N k ^ j := by
  intro he
  have hne : stepRoot N k ^ i ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h : stepRoot N k ^ (j - i) = 1 := by
    apply mul_left_cancel₀ hne
    rw [← pow_add, Nat.add_sub_of_le hi.le, mul_one, he]
  exact stepRoot_nontrivial (by omega) (show j - i < len N k by omega) h

/-- The points that remain after truncation have distinct unit waves. -/
theorem retained_waves_injective (N k : ℕ) :
    Function.Injective (fun l : Fin (N - k + 1) => wave 1 (node N k l.val)) := by
  intro i j he
  have hgeom (l : ℕ) :
      wave 1 (node N k l) = wave 1 (-radius N k) * stepRoot N k ^ l := by
    simpa using wave_node_geom N k 1 l
  change wave 1 (node N k i.val) = wave 1 (node N k j.val) at he
  rw [hgeom, hgeom] at he
  have hne : wave 1 (-radius N k) ≠ 0 := Complex.exp_ne_zero _
  have hp := mul_left_cancel₀ hne he
  apply Fin.ext
  have hmax : N - k + 1 ≤ len N k := by unfold len; omega
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact False.elim (stepRoot_separates h (j.isLt.trans_le hmax) hp)
  · exact h
  · exact False.elim (stepRoot_separates h (i.isLt.trans_le hmax) hp.symm)

end TrigonometricGaps.Grid
