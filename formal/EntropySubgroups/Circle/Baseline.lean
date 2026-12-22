import EntropySubgroups.Heat.Upper
import Mathlib.Analysis.Real.Pi.Bounds

/-! A universal explicit bound for the loss from the wrapped noise. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

theorem unit_noise_log (x : ℝ) : log (k 0 x) ≤ 1/2 := by
  have hex (a : ℝ) : ∃ z ∈ Set.Icc a (a+1), k 0 z ≤ 1 := by
    obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (show a ≤ a+1 by linarith)) (k_continuous 0).continuousOn
    have he : (∫ t in a..(a+1), k 0 t) = 1 := by
      rw [(k_periodic 0).intervalIntegral_add_eq a 0]
      simpa using integral_k 0 0
    have hh := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => k 0 z)
      (show a ≤ a+1 by linarith) (continuous_const.intervalIntegrable _ _)
      ((k_continuous 0).intervalIntegrable _ _) (fun _ hx => hm hx)
    rw [he, intervalIntegral.integral_const] at hh
    exact ⟨z, hz, by simpa using hh⟩
  have hu : ∃ y : ℝ, y^2 ≤ 1 ∧ 0 ≤ y*k₁ 0 x ∧ k 0 (x+y) ≤ 1 := by
    rcases le_total 0 (k₁ 0 x) with ha | ha
    · obtain ⟨z, ⟨hl,hr⟩, hz⟩ := hex x
      refine ⟨z-x, ?_, mul_nonneg (by linarith) ha, by simpa using hz⟩
      nlinarith only [hl, hr]
    · obtain ⟨z, ⟨hl,hr⟩, hz⟩ := hex (x-1)
      refine ⟨z-x, ?_, mul_nonneg_of_nonpos_of_nonpos (by linarith) ha, by simpa using hz⟩
      nlinarith only [hl, hr]
  obtain ⟨y, hy, hn, hz⟩ := hu
  have hb := kernel_log_shift 0 x y
  rw [exp_zero, one_mul] at hb
  have hp := k_pos 0 x
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb, hn, mul_le_mul_of_nonneg_left hy hp.le,
    mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos (k_pos 0 _).le hz)]

theorem baseline_bound (L : ℝ) (_hL : 0 ≤ L) : L + noiseH L - noiseH 0 ≤ 3 := by
  have hk := k_continuous 0
  have hc := hk.mul (hk.log fun x => (k_pos 0 x).ne')
  have he : -noiseH 0 ≤ 1/2 := by
    have hi : (∫ x in (0:ℝ)..1, k 0 x * log (k 0 x)) ≤
        ∫ x in (0:ℝ)..1, k 0 x * (1/2) := by
      exact intervalIntegral.integral_mono zero_le_one (hc.intervalIntegrable _ _)
        ((hk.mul continuous_const).intervalIntegrable _ _)
        (fun x => mul_le_mul_of_nonneg_left (unit_noise_log x) (k_pos _ _).le)
    have hz : (∫ x in (0:ℝ)..1, k 0 x) = 1 := by simpa using integral_k 0 0
    rw [intervalIntegral.integral_mul_const, hz, one_mul] at hi
    simpa only [noiseH, neg_neg] using hi
  have hu := noiseH_upper L
  rw [log_inv] at hu
  have hl := Real.log_le_sub_one_of_pos (show 0 < √(2*π) by positivity)
  have hr : √(2*π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pi_lt_four]⟩
  linarith only [hu, hl, hr, he]

end EntropySubgroups.Circle
