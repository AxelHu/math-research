import RestrictionMoments.Asymptotic

/-!
# The moment order and the smaller block at double logarithmic scales
-/

namespace RestrictionMoments

noncomputable section
open Real Filter
open scoped Topology

def scale (N : ℕ) := log (log (2 * (N : ℝ)))

def order (ρ : ℝ) (N : ℕ) := 2 * ⌈ρ * scale N / 2⌉₊

def removed (n : ℕ) := ⌈exp ((n : ℝ)^9)⌉₊

theorem scale_top : Tendsto scale atTop atTop := by
  exact tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop))

theorem order_even (ρ : ℝ) (N : ℕ) : Even (order ρ N) :=
  even_two_mul _

theorem order_ge (ρ : ℝ) (N : ℕ) : ρ * scale N ≤ (order ρ N : ℝ) := by
  unfold order
  push_cast
  linarith [Nat.le_ceil (ρ * scale N / 2)]

theorem order_top {ρ : ℝ} (hρ : 0 < ρ) : Tendsto (order ρ) atTop atTop :=
  (tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono' atTop
    (Eventually.of_forall (order_ge ρ)) (scale_top.const_mul_atTop hρ))

theorem order_ratio {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun N => (order ρ N : ℝ) / scale N) atTop (𝓝 ρ) := by
  have h : Tendsto (fun N => ρ + 2 / scale N) atTop (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop scale_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with N hN
    exact (le_div_iff₀ hN).mpr (order_ge ρ N)
  · filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with N hN
    rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne', order]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ ρ * scale N / 2 by positivity)]

theorem removed_scale {n : ℕ} (hn : 0 < n) :
    0 ≤ scale (removed n) ∧ scale (removed n) ≤ log 4 + 9 * log n := by
  let x := (n : ℝ)^9
  have h₀ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := one_le_pow₀ h₀
  have he : 1 ≤ exp x := one_le_exp_iff.mpr (zero_le_one.trans hx)
  have hl : exp x ≤ (removed n : ℝ) := Nat.le_ceil x.exp
  have hu : (removed n : ℝ) ≤ exp x + 1 := (Nat.ceil_lt_add_one (exp_pos x).le).le
  have h₁ : 1 ≤ log (2 * (removed n : ℝ)) := by
    apply hx.trans
    rw [← log_exp x]
    exact log_le_log (exp_pos x) (by linarith)
  have h₂ : log (2 * (removed n : ℝ)) ≤ 4 * x := by
    refine (log_le_log (by linarith : 0 < 2 * (removed n : ℝ))
      (by linarith : 2 * (removed n : ℝ) ≤ 4 * exp x)).trans ?_
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  refine ⟨log_nonneg h₁, (log_le_log (zero_lt_one.trans_le h₁) h₂).trans ?_⟩
  unfold x
  rw [log_mul (by norm_num) (by positivity), log_pow]
  norm_num

theorem removed_ratio {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun N => scale (removed (order ρ N)) / scale N) atTop (𝓝 0) := by
  have hn := order_top hρ
  have h₁ : Tendsto (fun N => log 4 / (order ρ N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h₂ := (tendsto_const_nhds (x := (9 : ℝ))).mul (log_order hn)
  have h₃ := (h₁.add h₂).mul (order_ratio hρ)
  simp only [mul_zero, add_zero, zero_mul] at h₃
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
  · filter_upwards [hn.eventually (eventually_gt_atTop 0),
      scale_top.eventually (eventually_gt_atTop 0)] with N ho hN
    exact div_nonneg (removed_scale ho).1 hN.le
  · filter_upwards [hn.eventually (eventually_gt_atTop 0),
      scale_top.eventually (eventually_gt_atTop 0)] with N ho hN
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_mul_cancel₀ _
      (show (order ρ N : ℝ) ≠ 0 by positivity)]
    exact div_le_div_of_nonneg_right (removed_scale ho).2 hN.le

theorem removed_smaller {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N in atTop, removed (order ρ N) < N := by
  filter_upwards [(removed_ratio hρ).eventually_lt_const zero_lt_one,
    scale_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hl hN hn
  rw [div_lt_one hN] at hl
  by_contra! h
  have ho : (1 : ℝ) ≤ N := by exact_mod_cast hn
  exact hl.not_ge (log_le_log (log_pos (by linarith : 1 < 2 * (N : ℝ)))
    (log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr h) (by norm_num))))

end
end RestrictionMoments
