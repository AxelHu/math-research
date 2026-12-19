import CoordinateLaws.CapWindow

/-! A discrete stationarity test, including ties. For any proper optimal
cap k, the transformed order differs from log k minus the weighted mean
log count by strictly less than 1/k. No monotonicity of the continuous
turning profile or asymptotic remainder is required. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {q m : ℝ} {k : ℕ}

theorem log_step_upper {x : ℝ} (hx : 0 < x) :
    (x + 1) * (log (x + 1) - log x) ≤ 1 + 1 / x := by
  have hp := add_pos hx zero_lt_one
  have h := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne'] at h
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  field_simp
  ring

theorem log_step_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - 1 / (x + 1) ≤ x * (log (x + 1) - log x) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have hp := add_pos h zero_lt_one
  have hlog := log_le_sub_one_of_pos (div_pos h hp)
  rw [log_div h.ne' hp.ne'] at hlog
  have he : x * (x / (x + 1) - 1) = 1 / (x + 1) - 1 := by
    field_simp
    ring
  linarith only [he, mul_le_mul_of_nonneg_left hlog hx]

theorem gain_next_bound (hq : q < 1) (hk : 0 < k) (h : gain q m (k+1) < gain q m k) :
    q / (1-q) < log k - m + 1 / (k : ℝ) := by
  have hp := sub_pos.mpr hq
  rw [div_lt_iff₀ hp]
  unfold gain at h
  rw [Nat.cast_add, Nat.cast_one] at h
  linarith only [h, mul_le_mul_of_nonneg_left (log_step_upper (Nat.cast_pos.mpr hk)) hp.le]

theorem gain_prev_bound (hq : q < 1) (h : gain q m k < gain q m (k+1)) :
    log (k+1 : ℕ) - m - 1 / ((k+1 : ℕ) : ℝ) < q / (1-q) := by
  have hp := sub_pos.mpr hq
  rw [lt_div_iff₀ hp, Nat.cast_add, Nat.cast_one]
  unfold gain at h
  rw [Nat.cast_add, Nat.cast_one] at h
  linarith only [h, mul_le_mul_of_nonneg_left (log_step_lower (Nat.cast_nonneg k)) hp.le]

variable {ι : Type*} [Fintype ι] {c : ι → ℕ}

def capProfile (c : ι → ℕ) (k : ℕ) := log k - meanLog (cap c k)

def stationaryOrder (c : ι → ℕ) (k : ℕ) :=
  capProfile c k / (1 + capProfile c k)

theorem cap_mean_bounds (hm : 0 < mass (cap c k)) :
    0 ≤ meanLog (cap c k) ∧ meanLog (cap c k) ≤ log k := by
  apply meanLog_between hm
  intro i hi
  exact ⟨log_nonneg (by exact_mod_cast hi), log_le_log (Nat.cast_pos.mpr hi)
    (Nat.cast_le.mpr (min_le_right _ _))⟩

theorem stationary_close {f δ : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hf : 0 ≤ f)
    (h : |q / (1-q) - f| < δ) : |q - f / (1+f)| < δ := by
  have hp := sub_pos.mpr hq'
  have hu : 0 < 1 + f := by linarith
  have hd := lt_of_le_of_lt (abs_nonneg _) h
  have hu' := div_mul_cancel₀ q hp.ne'
  obtain ⟨hlo,hhi⟩ := abs_lt.mp h
  have hf' := div_mul_cancel₀ f hu.ne'
  rw [abs_lt]
  constructor
  · apply (mul_lt_mul_iff_left₀ hu).mp
    linarith only [hu', hf', mul_lt_mul_of_pos_right hlo hp, mul_nonneg hd.le (add_nonneg hq hf)]
  apply (mul_lt_mul_iff_left₀ hu).mp
  linarith only [hu', hf', mul_lt_mul_of_pos_right hhi hp, mul_nonneg hd.le (add_nonneg hq hf)]

theorem cap_stationary_window [Nonempty ι] (hq : 0 ≤ q) (hq' : q < 1)
    (hk : 0 < k) (ht : k < largest c) (hm : Maximizes q c (cap c k)) :
    |q / (1-q) - capProfile c k| < 1 / (k : ℝ) ∧
    |q - stationaryOrder c k| < 1 / (k : ℝ) := by
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty c
  have hki : k < c i := ht.trans_eq hi
  have he : cap c k i = k := min_eq_right hki.le
  have hnext := strict_gain hq hm i (show k+1 ≤ c i from hki) (by rw [he]; omega)
  have hprev := strict_gain hq hm i (show k-1 ≤ c i by omega) (by rw [he]; omega)
  rw [he] at hnext hprev
  have hlo := gain_prev_bound (k := k-1) (m := meanLog (cap c k)) hq'
    (by rwa [Nat.sub_add_cancel hk])
  rw [Nat.sub_add_cancel hk] at hlo
  have h : |q / (1-q) - capProfile c k| < 1 / (k : ℝ) := by
    rw [capProfile, abs_lt]
    constructor
    · linarith only [hlo]
    linarith only [gain_next_bound hq' hk hnext]
  exact ⟨h, stationary_close hq hq' (sub_nonneg.mpr (cap_mean_bounds hm.1.2).2) h⟩

end CoordinateLaws.Optimal
