import TrigonometricGaps.WeightsGrid

/-!
# The extremal cosine weights

Truncating the product after d factors shifts the Fourier indices by at
most d. This gives the required zeros without computing any coefficients.
-/

noncomputable section

open Real TrigonometricGaps.Exchange

namespace TrigonometricGaps.Grid

private def partialWeight (N k d : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range d, (cos x + cos (angle N k j))

/-- The product W from the paper, with exactly k factors. -/
def cosineWeight (N k : ℕ) (x : ℝ) : ℝ := partialWeight N k k x

private theorem radius_angle_sum {N k : ℕ} (h : k < N) :
    radius N k + angle N k k = π := by
  have hL : (0 : ℝ) < len N k := Nat.cast_pos.mpr (len_pos N k)
  unfold radius angle
  rw [Nat.cast_sub h.le]
  field_simp
  unfold len
  push_cast
  ring

private theorem retained_bound {N k l : ℕ} (hl : l ≤ N - k) :
    |node N k l| ≤ radius N k := by
  have hL : (0 : ℝ) < len N k := Nat.cast_pos.mpr (len_pos N k)
  have hstep : 0 ≤ 2 * π * l / len N k := by positivity
  have hud : 2 * π * l / len N k ≤ 2 * radius N k := by
    unfold radius
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    calc
      2 * π * l ≤ 2 * π * (↑(N - k) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by positivity)
      _ = _ := by ring
  unfold node
  exact abs_le.mpr ⟨le_add_of_nonneg_right hstep, by linarith⟩

/-- All retained weights are strictly positive, including both endpoints. -/
theorem cosineWeight_pos {N k l : ℕ} (h : k < N) (hl : l ≤ N - k) :
    0 < cosineWeight N k (node N k l) := by
  have hL : (0 : ℝ) < len N k := Nat.cast_pos.mpr (len_pos N k)
  unfold cosineWeight partialWeight
  apply Finset.prod_pos
  intro j hj
  have hjk : (j : ℝ) < k := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
  have hangle : angle N k j < angle N k k := by
    unfold angle
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) pi_pos) hL
  have hpos : 0 < angle N k j := by unfold angle; positivity
  have hx : |node N k l| < π - angle N k j := by
    linarith [retained_bound (N := N) (k := k) hl, radius_angle_sum h]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (sub_le_self π hpos.le) hx
  rw [Real.cos_pi_sub, Real.cos_abs] at hc
  linarith

/-- The omitted nodes before and after pi have angular offsets c_(N-l)
and c_(l-N-1), respectively. -/
theorem cosineWeight_omitted {N k l : ℕ} (h : k < N)
    (hl : N - k < l) (hu : l < len N k) :
    cosineWeight N k (node N k l) = 0 := by
  have hL : (0 : ℝ) < len N k := Nat.cast_pos.mpr (len_pos N k)
  by_cases hmid : l ≤ N
  · have hj : N - l ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hx : node N k l = π - angle N k (N - l) := by
      unfold node radius angle
      rw [Nat.cast_sub h.le, Nat.cast_sub hmid]
      field_simp
      unfold len
      push_cast
      ring
    apply Finset.prod_eq_zero hj
    rw [hx, Real.cos_pi_sub, neg_add_cancel]
  · have hj : l - (N + 1) ∈ Finset.range k := by
      unfold len at hu
      exact Finset.mem_range.mpr (by omega)
    have hx : node N k l = angle N k (l - (N + 1)) + π := by
      unfold node radius angle
      rw [Nat.cast_sub h.le, Nat.cast_sub (show N + 1 ≤ l by omega)]
      field_simp
      unfold len
      push_cast
      ring
    apply Finset.prod_eq_zero hj
    rw [hx, Real.cos_add_pi, neg_add_cancel]

private theorem cos_as_pair (x : ℝ) :
    (cos x : ℂ) = (wave 1 x + wave (-1) x) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp [wave, pole, mul_comm Complex.I]

private theorem factor_step (N k d n : ℕ) (hn : 0 < n) (x : ℝ) :
    (partialWeight N k (d + 1) x : ℂ) * wave n x =
      ((partialWeight N k d x : ℂ) * wave (↑(n + 1 : ℕ)) x +
       (partialWeight N k d x : ℂ) * wave (↑(n - 1 : ℕ)) x) * (2 : ℂ)⁻¹ +
      (partialWeight N k d x : ℂ) * wave n x * (cos (angle N k d) : ℂ) := by
  unfold partialWeight
  rw [Finset.prod_range_succ, Complex.ofReal_mul, Complex.ofReal_add, cos_as_pair x,
    Nat.cast_add, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_eq_add_neg,
    wave_add, wave_add]
  ring

private theorem partial_zero {N k d n : ℕ} (hd : d < n) (hu : n + d < len N k) :
    (∑ l ∈ Finset.range (len N k),
      (partialWeight N k d (node N k l) : ℂ) * wave n (node N k l)) = 0 := by
  induction d generalizing n with
  | zero =>
    simpa only [partialWeight, Finset.range_zero, Finset.prod_empty, Complex.ofReal_one,
      one_mul] using full_grid_zero (N := N) (k := k) hd (by omega)
  | succ d ih =>
    have h₁ := ih (n := n + 1) (by omega) (by omega)
    have h₂ := ih (n := n - 1) (by omega) (by omega)
    have h₃ := ih (n := n) (by omega) (by omega)
    simp_rw [factor_step N k d n (by omega)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
      h₁, h₂, h₃]
    simp

/-- Restrict the full-grid identity to the retained nodes. -/
theorem cosineWeight_zero {N k n : ℕ} (h : k < N) (hn : k < n) (hu : n ≤ N) :
    (∑ l : Fin (N - k + 1),
      (cosineWeight N k (node N k l.val) : ℂ) * wave n (node N k l.val)) = 0 := by
  let f := fun l => (cosineWeight N k (node N k l) : ℂ) * wave n (node N k l)
  have hsize : N - k + 1 ≤ len N k := by unfold len; omega
  change (∑ l : Fin (N - k + 1), f l.val) = 0
  rw [Fin.sum_univ_eq_sum_range f]
  calc
    ∑ l ∈ Finset.range (N - k + 1), f l =
        ∑ l ∈ Finset.range (len N k), f l := by
      apply Finset.sum_subset (Finset.range_mono hsize)
      intro l hl hlo
      have he := cosineWeight_omitted h
        (show N - k < l by simpa [Finset.mem_range] using hlo) (Finset.mem_range.mp hl)
      simp [f, he]
    _ = 0 := partial_zero (N := N) (k := k) hn (by unfold len; omega)

end TrigonometricGaps.Grid
