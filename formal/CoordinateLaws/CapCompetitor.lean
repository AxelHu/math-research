import CoordinateLaws.StationaryWindow

/-! Score against cap one at the continuous stationary order. A finite,
explicit exclusion criterion holds for the discrete optimum, without
assuming that k belongs to an increasing part of its gap. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι] {c : ι → ℕ} {k : ℕ} {q : ℝ}

def capOneTest (c : ι → ℕ) (k : ℕ) : ℝ :=
  log (mass (cap c k) / ((Fintype.card ι : ℝ) * k)) +
    stationaryOrder c k * (1 + log k)

theorem cap_one_score (hc : ∀ i, 0 < c i) (q : ℝ) :
    logValue q (cap c 1) = log (Fintype.card ι) := by
  have h (i : ι) : cap c 1 i = 1 := min_eq_right (hc i)
  simp [logValue, mass, meanLog, h]

variable [Nonempty ι]

theorem cap_one_advantage (hc : ∀ i, 0 < c i) (hk : 0 < k) (hm : 0 < mass (cap c k))
    (q : ℝ) :
    logValue q (cap c k) - logValue q (cap c 1) =
    capOneTest c k + (q - stationaryOrder c k) * meanLog (cap c k) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hf : 0 ≤ capProfile c k := sub_nonneg.mpr (cap_mean_bounds hm).2
  have hq : stationaryOrder c k * (1 + capProfile c k) = capProfile c k :=
    div_mul_cancel₀ _ (show 0 < 1 + capProfile c k by positivity).ne'
  rw [cap_one_score hc, logValue, capOneTest, log_div hm.ne' (mul_pos hcard hk').ne',
    log_mul hcard.ne' hk'.ne']
  unfold capProfile at hq
  linarith only [hq]

theorem cap_one_necessary (hc : ∀ i, 0 < c i) (hq : 0 ≤ q) (hq' : q < 1)
    (hk : 1 < k) (ht : k < largest c) (hm : Maximizes q c (cap c k)) :
    - (log k / k) < capOneTest c k := by
  have hk' : 0 < k := Nat.zero_lt_of_lt hk
  have h1 : cap c 1 ∈ pool c :=
    mem_union.mpr (Or.inl (mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl,
      (hk.trans ht).le⟩, rfl⟩))
  have hs := raw_max hq hm h1
  have he := cap_one_advantage hc hk' hm.1.2 q
  have hw := (cap_stationary_window hq hq' hk' ht hm).2
  obtain ⟨hlo,hhi⟩ := cap_mean_bounds hm.1.2
  have hlog : 0 < log k := log_pos (by exact_mod_cast hk)
  have hstep :
      (q - stationaryOrder c k) * meanLog (cap c k) < 1 / (k : ℝ) * log k := by
    calc
      _ ≤ |q - stationaryOrder c k| * meanLog (cap c k) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hlo
      _ ≤ |q - stationaryOrder c k| * log k :=
        mul_le_mul_of_nonneg_left hhi (abs_nonneg _)
      _ < _ := mul_lt_mul_of_pos_right hw hlog
  rw [one_div, inv_mul_eq_div] at hstep
  linarith only [hs,he,hstep]

theorem cap_one_exclusion (hc : ∀ i, 0 < c i) (hk : 1 < k) (ht : k < largest c)
    (htest : capOneTest c k ≤ - (log k / k)) : ¬ LeadsBelow c k := by
  rintro ⟨a,b,ha,hab,hb,h⟩
  obtain ⟨q,haq,hqb⟩ := exists_between hab
  exact htest.not_gt (cap_one_necessary hc (ha.trans haq.le) (hqb.trans_le hb)
    hk ht ((h q haq hqb _).mpr rfl))

end CoordinateLaws.Optimal
