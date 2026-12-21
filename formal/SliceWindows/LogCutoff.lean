import SliceWindows.Epochs

/-!
# A monotone criterion and its double-logarithmic form

The natural logarithm is only used on positive inputs in the eventual
inequalities. Keeping the statements as inequalities avoids division by a
window that can be zero during the initial epochs.
-/

open Finset Filter Topology

noncomputable section

namespace SliceWindows

def AboveLog (b : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ j : ℕ in atTop, Real.log (j : ℝ) ≤ a * b j

def AboveLogLog (w : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) ≤ a * w n

variable {b w : ℕ → ℕ}

theorem AboveLog.admissible (h : AboveLog b) : Admissible b := by
  intro a ha
  have hg : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (a/2) (by linarith))
  apply (summable_nat_add_iff (N+1)).1
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    ((summable_nat_add_iff (N+1)).2 hg)
  intro i
  generalize hj : i + (N+1) = j
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hineq : -a * b j ≤ -(2 * Real.log j) := by
    linarith [hN j (by omega)]
  calc
    _ ≤ Real.exp (-(2 * Real.log j)) := Real.exp_le_exp.mpr hineq
    _ = _ := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hjp, one_div, sq]

theorem Admissible.aboveLog (h : Admissible b) (hm : Monotone b) : AboveLog b := by
  intro a ha
  obtain ⟨C,_,hc⟩ := h.thin (a/2) (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C^2 : ℝ)), eventually_ge_atTop (1 : ℕ)] with j hj hj1
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjc : (j : ℝ) ≤ C * Real.exp (a/2 * b j) := by
    simpa using hc (b j) (range j) (fun i hi => hm (mem_range.mp hi).le)
  apply (Real.log_le_iff_le_exp hjp).2
  by_contra! he
  have hs : Real.exp (a/2 * b j) ^ 2 < j := by
    rw [sq, ← Real.exp_add]
    convert he using 2
    ring
  change C ^ 2 ≤ (j : ℝ) at hj
  nlinarith [sq_nonneg (C - Real.exp (a/2 * b j))]

theorem monotone_admissible_iff (hm : Monotone b) : Admissible b ↔ AboveLog b :=
  ⟨fun h => h.aboveLog hm, AboveLog.admissible⟩

/-- The two inequalities record the minimum and a witness for each epoch. -/
structure EpochMin (w b : ℕ → ℕ) : Prop where
  lower : ∀ {j n : ℕ}, 2 ^ j ≤ n → n < 2 ^ (j+1) → b j ≤ w n
  attained : ∀ j : ℕ, ∃ n : ℕ, 2 ^ j ≤ n ∧ n < 2 ^ (j+1) ∧ w n = b j

theorem monotone_epochMin (hm : Monotone w) :
    EpochMin w (fun j => w (2 ^ j)) where
  lower _h _ := hm _h
  attained j := ⟨2 ^ j, le_rfl, pow_lt_pow_right₀ (by decide) (by omega), rfl⟩

lemma log2_half : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

lemma loglog_epoch_bounds {j n : ℕ} (hj : 4 ≤ j)
    (hn : 2^j ≤ n) (hn' : n < 2^(j+1)) :
    Real.log (n : ℝ) > 0 ∧ Real.log j ≤ 2 * Real.log (Real.log n) ∧
    Real.log (Real.log n) ≤ 2 * Real.log j := by
  have hjr : 4 ≤ (j : ℝ) := by exact_mod_cast hj
  have hk : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn)
  have hlow : (j : ℝ)/2 ≤ Real.log n := by
    have t := Real.log_le_log (show (0:ℝ) < 2^j by positivity)
      (show (2:ℝ)^j ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at t
    nlinarith [log2_half]
  have hhigh : Real.log n ≤ (j : ℝ) + 1 := by
    have t := Real.log_le_log hk (show (n:ℝ) ≤ 2^(j+1) by exact_mod_cast hn'.le)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at t
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hr : 0 < Real.log n := by linarith
  refine ⟨hr, ?_, ?_⟩
  · have hsq : (j:ℝ) ≤ Real.log n ^ 2 := by
      nlinarith [sq_nonneg (Real.log n - 2)]
    have t := Real.log_le_log (by linarith : (0:ℝ) < j) hsq
    rw [Real.log_pow] at t
    norm_num at t
    exact t
  · have hsq : Real.log n ≤ (j:ℝ) ^ 2 := by nlinarith
    have t := Real.log_le_log hr hsq
    rw [Real.log_pow] at t
    norm_num at t
    exact t

theorem EpochMin.log_iff_loglog (he : EpochMin w b) :
    AboveLog b ↔ AboveLogLog w := by
  constructor
  · intro h a ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h (a/2) (by linarith))
    filter_upwards [eventually_ge_atTop (2^(max N 4) : ℕ)] with n hn
    have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
    have hj := (Nat.le_log2 hn0).2 hn
    have h1 := Nat.log2_self_le hn0
    have h2 : n < 2^(n.log2+1) := Nat.lt_log2_self
    have hh := loglog_epoch_bounds (le_of_max_le_right hj) h1 h2
    have hb := mul_le_mul_of_nonneg_left
      (show (b n.log2 : ℝ) ≤ w n by exact_mod_cast he.lower h1 h2) ha.le
    linarith [hN n.log2 (le_of_max_le_left hj)]
  · intro h a ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h (a/2) (by linarith))
    filter_upwards [eventually_ge_atTop (max N 4)] with j hj
    obtain ⟨n, hn, hn', hb⟩ := he.attained j
    have ht := hN n (le_trans (le_of_max_le_left hj)
      (le_trans Nat.lt_two_pow_self.le hn))
    rw [hb] at ht
    linarith [(loglog_epoch_bounds (le_of_max_le_right hj) hn hn').2.1]

/-- A sharp cutoff for nondecreasing windows. -/
theorem monotone_window_iff (hm : Monotone w) :
    Admissible (fun j => w (2 ^ j)) ↔ AboveLogLog w := by
  have hb : Monotone (fun j => w (2 ^ j)) :=
    fun _ _ h => hm (Nat.pow_le_pow_right (by decide) h)
  exact (monotone_admissible_iff hb).trans (monotone_epochMin hm).log_iff_loglog

end SliceWindows
