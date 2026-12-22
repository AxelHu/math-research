import EntropySubgroups.Theta.Dual

/-!
# Quantitative decay of the normalized discrete Gaussian partition function

For small scales, the quartic second moment controls the change in the
partition function. Above a fixed threshold, the single lattice point
one in the dual second moment gives the required exponential gap.
Both estimates keep the separation factor, including at equal scales.
-/

noncomputable section

open Real

namespace EntropySubgroups.Theta

variable {s r a : ℝ}

private theorem lower_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ log x - log y := by
  have h := one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [sub_div, div_self hx.ne', ← log_div hx.ne' hy.ne']
  simpa only [inv_div] using h

private theorem upper_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  simpa only [sub_div, div_self hy.ne'] using h

private theorem scale_log (hs : 0 < s) (hr : 0 < r) :
    (1-s^2/r^2)/2 ≤ log r - log s := by
  have h := lower_log (sq_pos_of_pos hr) (sq_pos_of_pos hs)
  rw [sub_div, div_self (sq_pos_of_pos hr).ne', log_pow, log_pow, Nat.cast_ofNat] at h
  linarith only [h]

private theorem rawSecond_small {A : ℝ} (hA : 0 < A) (ha : 8*A*a^2 ≤ 1)
    (h : rawSecond r ≤ A*r^4) (hs : 0 < s) (hsa : s ≤ a) (hrr : r^2 ≤ 2*s^2) :
    rawSecond r ≤ s^2/2 := by
  have hu : 8*A*s^2 ≤ 1 := by
    apply le_trans _ ha
    gcongr
  calc
    _ ≤ A * (r^2)^2 := by rw [show (r^2)^2 = r^4 by ring]; exact h
    _ ≤ A * (2*s^2)^2 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg s)]

private theorem small_gap (hs : 0 < s) (hr : s ≤ r) (h : rawSecond r ≤ s^2/2) :
    1/4 * (1-s^2/r^2) ≤ log (theta s) - log (theta r) := by
  have hr' := hs.trans_le hr
  have hZ : log (partition r) - log (partition s) ≤ (1-s^2/r^2)/4 := by
    have hd : 0 ≤ 1/(2*s^2) - 1/(2*r^2) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by gcongr))
    calc
      _ ≤ (partition r - partition s) / partition s :=
        upper_log (partition_pos hr') (partition_pos hs)
      _ ≤ partition r - partition s :=
        div_le_self (sub_nonneg.mpr (partition_mono hs hr)) (one_le_partition hs)
      _ ≤ (1/(2*s^2) - 1/(2*r^2)) * rawSecond r := by
        linarith only [partition_tangent hr' hs]
      _ ≤ (1/(2*s^2) - 1/(2*r^2)) * (s^2/2) := mul_le_mul_of_nonneg_left h hd
      _ = _ := by field_simp; ring
  rw [theta, theta, log_div (partition_pos hs).ne' hs.ne',
    log_div (partition_pos hr').ne' hr'.ne']
  linarith only [scale_log hs hr', hZ]

private theorem first_dual_term (hr : 0 < r) :
    exp (-2 * π^2 * r^2) ≤ rawSecond (dualScale r) := by
  have h := (kernel_second_summable (dualScale_pos hr)).le_tsum (1 : ℤ)
    (fun z _ => mul_nonneg (sq_nonneg _) (kernel_pos _ _).le)
  simpa only [Int.cast_one, one_pow, one_mul, kernel_dual hr, mul_one, rawSecond] using h

private theorem dual_partition_gap (hs : 0 < s) (hr : s ≤ r) (hrr : r^2 ≤ 2*s^2) :
    2 * π^2 * (r^2-s^2) * exp (-(4*π^2)*s^2) ≤
      partition (dualScale s) - partition (dualScale r) := by
  have hr' := hs.trans_le hr
  have ha := partition_tangent (dualScale_pos hr') (dualScale_pos hs)
  have hd : 1/(2*(dualScale r)^2) - 1/(2*(dualScale s)^2) = 2 * π^2 * (r^2-s^2) := by
    unfold dualScale
    field_simp
  rw [hd] at ha
  have hsr : s^2 ≤ r^2 := by gcongr
  have he : exp (-(4*π^2)*s^2) ≤ exp (-2 * π^2 * r^2) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hrr (sq_nonneg π)]
  exact (mul_le_mul_of_nonneg_left (he.trans (first_dual_term hr'))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hsr))).trans ha

private theorem large_gap (ha : 0 < a) (hs : a ≤ s) (hr : s ≤ r)
    (hrr : r^2 ≤ 2*s^2) :
    (2 * π^2 * a^2 / partition (dualScale a)) * exp (-(4*π^2)*s^2) * (1-s^2/r^2) ≤
      log (theta s) - log (theta r) := by
  have hs' := ha.trans_le hs
  have hr' := hs'.trans_le hr
  have hpa := partition_pos (dualScale_pos ha)
  have hps := partition_pos (dualScale_pos hs')
  have hpr := partition_pos (dualScale_pos hr')
  have hma := partition_mono (dualScale_pos hs') (dualScale_antitone ha hs)
  have hsr : s^2 ≤ r^2 := by gcongr
  have har : a^2 ≤ r^2 := by gcongr; exact hs.trans hr
  have hsep := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hr')).mpr hsr)
  rw [theta_dual hs', theta_dual hr', log_mul (by positivity) hps.ne',
    log_mul (by positivity) hpr.ne', add_sub_add_left_eq_sub]
  apply le_trans _ (lower_log hps hpr)
  calc
    _ ≤ (2 * π^2 * r^2 / partition (dualScale s)) * exp (-(4*π^2)*s^2) *
          (1-s^2/r^2) := by gcongr
    _ = (2 * π^2 * (r^2-s^2) * exp (-(4*π^2)*s^2)) / partition (dualScale s) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (dual_partition_gap hs' hr hrr) hps.le

/-- An absolute gap, with the exponent constant fixed at `4 * π^2`. -/
theorem log_gap_explicit :
    ∃ c : ℝ, 0 < c ∧ ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ √2 * s →
      c * exp (-(4*π^2)*s^2) * (1-s^2/r^2) ≤ log (theta s) - log (theta r) := by
  obtain ⟨A, hA, hu⟩ := rawSecond_quartic
  let a := √(1/(8*A))
  have ha : 0 < a := by unfold a; positivity
  have ha' : 8*A*a^2 ≤ 1 := by
    unfold a
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  let c := min (1/4 : ℝ) (2 * π^2 * a^2 / partition (dualScale a))
  have hp := partition_pos (dualScale_pos ha)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, fun s r hs hr hupp => ?_⟩
  have hr' := hs.trans_le hr
  have hsr : s^2 ≤ r^2 := by gcongr
  have hrr : r^2 ≤ 2*s^2 := by
    simpa only [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using
      pow_le_pow_left₀ hr'.le hupp 2
  have hsep := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hr')).mpr hsr)
  rcases le_total s a with h | h
  · have hb := rawSecond_small hA ha' (hu r hr') hs h hrr
    refine le_trans ?_ (small_gap hs hr hb)
    have he : exp (-(4*π^2)*s^2) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg π]) (sq_nonneg s))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hc.le he).trans (min_le_left _ _)) hsep
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le) hsep)
      (large_gap ha h hr hrr)

theorem log_gap :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ √2 * s →
      c * exp (-C*s^2) * (1-s^2/r^2) ≤ log (theta s) - log (theta r) := by
  obtain ⟨c, hc, h⟩ := log_gap_explicit
  exact ⟨c, 4*π^2, hc, by positivity, h⟩

end EntropySubgroups.Theta
