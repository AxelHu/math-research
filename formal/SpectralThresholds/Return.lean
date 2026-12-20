import SpectralThresholds.Displace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Simultaneous recurrence of a packet. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

open scoped Topology

theorem Packet.small_phase (F : Packet μ T) (x : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ phaseCost F x h < ε := by
  let Y (n : ℕ) (c : ↥F.freq) := (c : ℂ)^n
  have hy (n : ℕ) : Y n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    simp only [Y, norm_pow, F.unit c c.property, one_pow, le_refl]
  obtain ⟨a, _, φ, hφ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hy
  let H (n : ℕ) := φ (n+1) - φ n
  have hh (n : ℕ) : 0 < H n := Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self n))
  have hc (c : ℂ) (hc : c ∈ F.freq) :
      Tendsto (fun n => ‖c^(H n)-1‖^2 * ‖F.part c x‖^2) atTop (𝓝 0) := by
    have ht' : Tendsto (fun n => c^(φ n)) atTop (𝓝 (a ⟨c,hc⟩)) :=
      tendsto_pi_nhds.mp ht ⟨c,hc⟩
    have hd := ((ht'.comp (tendsto_add_atTop_nat 1)).sub ht').norm
    have he (n : ℕ) : ‖c^(H n)-1‖ = ‖c^(φ (n+1))-c^(φ n)‖ := by
      have he' : (c^(H n)-1) * c^(φ n) = c^(φ (n+1))-c^(φ n) := by
        rw [sub_mul, one_mul, ← pow_add, show H n + φ n = φ (n+1) from
          Nat.sub_add_cancel (hφ.monotone (Nat.le_succ _))]
      rw [← he', norm_mul, norm_pow, F.unit c hc, one_pow, mul_one]
    simp only [comp_apply, sub_self, norm_zero] at hd
    simp only [he]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (hd.pow 2).mul_const (‖F.part c x‖^2)
  have hr : Tendsto (fun n => phaseCost F x (H n)) atTop (𝓝 0) := by
    simpa only [sum_const_zero, phaseCost] using tendsto_finset_sum F.freq hc
  obtain ⟨n, hn⟩ := (hr.eventually_lt_const hε).exists
  exact ⟨H n, hh n, hn⟩

end SpectralThresholds
