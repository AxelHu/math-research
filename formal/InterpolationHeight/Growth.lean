import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential growth from a bounded closing cost

The hypotheses separate the linear-circuit argument (cutting and closing)
from the real limit argument. No uniformity in a growing choice of block
length is assumed.
-/

namespace InterpolationHeight
open Filter Topology Real

structure Bounds where
  H : ℕ → ℝ
  U : ℕ → ℝ
  c : ℝ
  b : ℕ
  pos : 0 < c
  base : U 0 = 1
  initial : ∀ n, 1 ≤ H n
  relax : ∀ n, H n ≤ U n
  cut : ∀ n m, U (n + m) ≤ U n * U m
  repeatBlock : ∀ n m, (c * U n) ^ m ≤ H ((n + b) * m)

namespace Bounds
variable (B : Bounds)

theorem posH (n : ℕ) : 0 < B.H n := zero_lt_one.trans_le (B.initial n)
theorem posU (n : ℕ) : 0 < B.U n := (B.posH n).trans_le (B.relax n)

theorem cut_many (n m : ℕ) : B.U (n * m) ≤ B.U n ^ m := by
  induction m with
  | zero => simp [B.base]
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (B.cut _ _).trans (mul_le_mul_of_nonneg_right ih (B.posU n).le)

noncomputable def rate : ℝ := ⨅ n : ℕ, log (B.U (n + 1)) / ((n + 1 : ℕ) : ℝ)

theorem rate_nonneg : 0 ≤ B.rate := by
  unfold rate
  apply le_ciInf
  intro n
  exact div_nonneg (log_nonneg ((B.initial _).trans (B.relax _))) (by positivity)

/-- Use the common length (n+b)m to compare arbitrary block sizes. -/
theorem close_le_rate (n : ℕ) (hn : 0 < n + B.b) :
    log (B.c * B.U n) / ↑(n + B.b) ≤ B.rate := by
  unfold rate
  apply le_ciInf
  intro m
  have h := (B.repeatBlock n (m+1)).trans (B.relax _)
  rw [Nat.mul_comm] at h
  have cmp := h.trans (B.cut_many (m+1) (n + B.b))
  have hlog := log_le_log (pow_pos (mul_pos B.pos (B.posU n)) _) cmp
  rw [log_pow, log_pow] at hlog
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by positivity)]
  simpa only [mul_comm] using hlog

theorem rate_le_open (n : ℕ) (hn : 0 < n) : B.rate ≤ log (B.U n) / ↑n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold rate
  apply ciInf_le _ j
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact div_nonneg (log_nonneg ((B.initial _).trans (B.relax _))) (by positivity)

theorem log_lower (n : ℕ) (hn : B.b < n) :
    n * B.rate + (log B.c - B.b * B.rate) ≤ log (B.H n) := by
  have h := (le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hn : (0:ℝ) < ↑(n - B.b))).mp
    (B.rate_le_open _ (Nat.sub_pos_of_lt hn))
  rw [Nat.cast_sub hn.le] at h
  have hclose := B.repeatBlock (n - B.b) 1
  rw [Nat.sub_add_cancel hn.le, Nat.mul_one, pow_one] at hclose
  have hlog := log_le_log (mul_pos B.pos (B.posU _)) hclose
  rw [log_mul B.pos.ne' (B.posU _).ne'] at hlog
  linarith

theorem log_upper (n : ℕ) :
    log (B.U n) ≤ n * B.rate + (B.b * B.rate - log B.c) := by
  by_cases more : 0 < n + B.b
  · have cmp := (div_le_iff₀ (by exact_mod_cast more : (0:ℝ) < ↑(n + B.b))).mp
      (B.close_le_rate n more)
    rw [log_mul B.pos.ne' (B.posU _).ne', Nat.cast_add] at cmp
    linarith
  · have zero : n = 0 := by omega
    have basecost : B.b = 0 := by omega
    have first := (B.repeatBlock 0 1).trans (B.relax _)
    rw [basecost, Nat.zero_add, Nat.zero_mul, pow_one, B.base, mul_one] at first
    rw [zero, B.base, log_one, basecost, Nat.cast_zero, zero_mul]
    linarith [log_nonpos B.pos.le first]

theorem rate_pos (doubling : ∀ m, (2 : ℝ) ^ m ≤ B.H (3 * m)) : 0 < B.rate := by
  suffices log 2 / 3 ≤ B.rate from (div_pos (log_pos (by norm_num)) (by norm_num)).trans_le this
  unfold rate
  apply le_ciInf
  intro m
  have h := (doubling (m + 1)).trans (B.relax _)
  rw [Nat.mul_comm] at h
  have hlog := log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) _) (h.trans (B.cut_many _ _))
  rw [log_pow, log_pow, Nat.cast_ofNat] at hlog
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  simpa only [mul_comm] using hlog

/-- Applies to either sequence, or any positive sequence between them. -/
theorem tendsto_root (V : ℕ → ℝ) (lo : ∀ n, B.H n ≤ V n) (hi : ∀ n, V n ≤ B.U n) :
    Tendsto (fun n : ℕ => V n ^ (1 / (n : ℝ))) atTop (𝓝 (exp B.rate)) := by
  have lim (d : ℝ) : Tendsto (fun n : ℕ => B.rate + d / n) atTop (𝓝 B.rate) := by
    simpa using (tendsto_const_nhds (x := B.rate)).add
      (tendsto_natCast_atTop_atTop.const_div_atTop d)
  have h : Tendsto (fun n : ℕ => log (V n) / n) atTop (𝓝 B.rate) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (lim (log B.c - B.b * B.rate)) (lim (B.b * B.rate - log B.c))
    · filter_upwards [eventually_gt_atTop B.b] with n hn
      have hp : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm B.rate]
      exact (B.log_lower n hn).trans (log_le_log (B.posH n) (lo n))
    · filter_upwards [eventually_gt_atTop B.b] with n hn
      have hp : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm B.rate]
      exact (log_le_log ((B.posH n).trans_le (lo n)) (hi n)).trans (B.log_upper n)
  apply ((Real.continuous_exp.tendsto _).comp h).congr'
  filter_upwards with n
  simp [Function.comp, Real.rpow_def_of_pos ((B.posH n).trans_le (lo n)), div_eq_mul_inv]

/-- With positive terminal costs the real triangle-inequality factor t
is absorbed by the t rows unavailable to interpolation. -/
theorem terminal_cost (n t k : ℕ) (budget : n + t ≤ k) (used : 0 < t)
    (growth : 0 < B.rate) {h : ℝ} (pos : 0 < h) (height : h ≤ t * (B.H n)^2) :
    log h ≤ 2 * (k * B.rate + (B.b * B.rate - log B.c)) - log (2 * B.rate) := by
  have upper := B.log_upper n
  have tpos : (0:ℝ) < t := by exact_mod_cast used
  have ht := log_le_sub_one_of_pos (show 0 < 2 * B.rate * t by positivity)
  rw [log_mul (by positivity) tpos.ne'] at ht
  have hcost := mul_le_mul_of_nonneg_right
    (show (n:ℝ) + t ≤ k by exact_mod_cast budget) growth.le
  have hlog := log_le_log pos height
  rw [log_mul tpos.ne' (pow_pos (B.posH n) 2).ne', log_pow, Nat.cast_ofNat] at hlog
  linarith [log_le_log (B.posH n) (B.relax n)]

end Bounds
end InterpolationHeight
