import BooleanThreshold.ClockStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A direct lower bound for the reciprocal of the common multiplier.
The potential accounts for the logarithmic correction in a single step. -/

noncomputable section
namespace BooleanThreshold

open Real

def multiplier (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n+1 => nextMultiplier (multiplier t n)

def potential (t : ℝ) : ℝ := 1/t + log t - 3*t

variable {t : ℝ}

theorem next_bounds (ht : 0 < t) (hu : t ≤ 1/4) :
    t/2 ≤ nextMultiplier t ∧ nextMultiplier t ≤ t ∧
    t^2 * (3/4) ≤ t - nextMultiplier t := by
  unfold nextMultiplier
  have hsq : t^2 ≤ 1/4 := by nlinarith
  have hfour := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  constructor
  · nlinarith [sq_nonneg (t^2)]
  · constructor <;> nlinarith only [hfour, sq_nonneg t]

theorem next_positive (ht : 0 < t) (hu : t ≤ 1/4) : 0 < nextMultiplier t :=
  lt_of_lt_of_le (by linarith) (next_bounds ht hu).1

theorem multiplier_bounds (ht : 0 < t) (hu : t ≤ 1/4) (n : ℕ) :
    0 < multiplier t n ∧ multiplier t n ≤ t := by
  induction n with
  | zero => exact ⟨ht, le_rfl⟩
  | succ n ih =>
    rw [multiplier]
    have h := ih.2.trans hu
    exact ⟨next_positive ih.1 h, (next_bounds ih.1 h).2.1.trans ih.2⟩

theorem inverse_gain (ht : 0 < t) (hu : t ≤ 1/4) :
    1/t + 1 ≤ 1 / nextMultiplier t := by
  have hw := next_positive ht hu
  have h : 0 ≤ 1-t-t^2 := by nlinarith
  field_simp
  unfold nextMultiplier
  nlinarith only [mul_nonneg (pow_nonneg ht.le 3) h]

theorem potential_gain (ht : 0 < t) (hu : t ≤ 1/4) :
    potential t + 1 ≤ potential (nextMultiplier t) := by
  have hw := next_positive ht hu
  have hb := next_bounds ht hu
  have hl := Real.log_le_sub_one_of_pos (div_pos ht hw)
  rw [log_div ht.ne' hw.ne'] at hl
  have hid : 1 / nextMultiplier t - t / nextMultiplier t - 1 / t =
      -(t^3 / nextMultiplier t) := by
    field_simp
    unfold nextMultiplier
    ring
  have hcost : t^3 / nextMultiplier t ≤ 2*t^2 := by
    apply (div_le_iff₀ hw).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb.1 (sq_nonneg t)]
  unfold potential
  linarith only [hl, hid, hcost, hb.2.2, sq_nonneg t]

theorem multiplier_growth (ht : 0 < t) (hu : t ≤ 1/4) (n : ℕ) :
    1/t + n ≤ 1 / multiplier t n ∧ potential t + n ≤ potential (multiplier t n) := by
  induction n with
  | zero => simp [multiplier]
  | succ n ih =>
    have hb := multiplier_bounds ht hu n
    have hx := inverse_gain hb.1 (hb.2.trans hu)
    have hy := potential_gain hb.1 (hb.2.trans hu)
    rw [multiplier, Nat.cast_succ]
    constructor <;> linarith only [ih.1, ih.2, hx, hy]

theorem multiplier_log (ht : 0 < t) (hu : t ≤ 1/4) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) + log n ≤ 1 / multiplier t n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hg := multiplier_growth ht hu n
  have hp := (multiplier_bounds ht hu n).1
  have h₁ := log_le_sub_one_of_pos (one_div_pos.mpr ht)
  have h₂ := log_le_log hn' (show (n:ℝ) ≤ 1 / multiplier t n by
    linarith only [hg.1, one_div_pos.mpr ht])
  rw [log_div one_ne_zero ht.ne', log_one] at h₁
  rw [log_div one_ne_zero hp.ne', log_one] at h₂
  unfold potential at hg
  linarith only [hg.2, h₁, h₂, hu, hp]

end BooleanThreshold
