import CutOverlaps.PacketGainBlAnnulus

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

variable {k : ℕ}

theorem Bounded.transfer (hf : Bounded f c r A)
    (hr : 0 < r) (outer : dist w c ≤ 2*r)
    (anchor : A < (2:ℝ)^k * ‖f w‖) :
    ∃ y, dist y c ≤ r ∧ A < (2:ℝ)^(2*k) * ‖f y‖ := by
  by_cases hw : dist w c ≤ r
  · exact ⟨w,hw,anchor.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _))⟩
  by_contra! small
  have h := hf.annulus hr small (not_le.mp hw) outer
  rw [norm_div,norm_pow,←dist_eq_norm] at h
  have pos := hr.trans (not_le.mp hw)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h₂ : (2:ℝ)^k * dist w c^k ≤ (4*r)^k := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (not_le_of_gt (mul_lt_mul_of_pos_right anchor
    (show 0 < dist w c^k by positivity)))
  calc
    (2:ℝ)^k * ‖f w‖ * dist w c^k = ‖f w‖ * (2^k * dist w c^k) := by ring
    _ ≤ ‖f w‖ * (4*r)^k := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
    _ ≤ _ := h

end DistinctPressure.PacketGain.Localization
