import CriticalPartners.Germ
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two vanishing scales and their separation from the source error. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

def time (r : ℝ) : ℝ := 1 - log r

def slow (r : ℝ) : ℝ := (time r)⁻¹

def guard (r : ℝ) : ℝ := r ^ ((1 : ℝ) / 3)

theorem guard_cube {r : ℝ} (hr : 0 ≤ r) : guard r ^ 3 = r := by
  unfold guard
  rw [← rpow_mul_natCast hr]
  norm_num

variable {ρ : ℕ → ℝ}

theorem time_limit (hr : Tendsto ρ atTop (𝓝[>] 0)) :
    Tendsto (fun i => time (ρ i)) atTop atTop := by
  have h := tendsto_log_nhdsGT_zero.comp hr
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [h.eventually (eventually_le_atBot (1 - b))] with i hi
  change log (ρ i) ≤ 1 - b at hi
  unfold time
  linarith

theorem slow_limit (hr : Tendsto ρ atTop (𝓝[>] 0)) :
    Tendsto (fun i => slow (ρ i)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (time_limit hr)

theorem guard_limit (hr : Tendsto ρ atTop (𝓝[>] 0)) :
    Tendsto (fun i => guard (ρ i)) atTop (𝓝[>] 0) := by
  obtain ⟨ht, hp⟩ := tendsto_nhdsWithin_iff.mp hr
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (continuous_rpow_const (by norm_num : 0 ≤ (1 : ℝ) / 3)).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, guard, zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using h
  · filter_upwards [hp] with i hi
    exact rpow_pos_of_pos hi _

theorem guard_below_powers (hr : Tendsto ρ atTop (𝓝[>] 0)) :
    BelowPowers (fun i => slow (ρ i)) (fun i => guard (ρ i)) := by
  intro m a ha
  have htime := time_limit hr
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (1/3) (by norm_num)).comp htime
  have h₂ := h₁.mul_const (exp (1/3))
  simp only [zero_mul, Function.comp_def, rpow_natCast] at h₂
  filter_upwards [h₂.eventually_lt_const ha, htime.eventually (eventually_gt_atTop 0),
    (tendsto_nhdsWithin_iff.mp hr).2] with i hi hp hr'
  have he : guard (ρ i) = exp (-(1/3) * time (ρ i)) * exp (1/3) := by
    unfold guard time
    rw [rpow_def_of_pos hr', ← exp_add]
    congr 1
    ring
  rw [slow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp m), he]
  linarith only [hi]

/-- Equivalent to the growth of n v_n² / g(n), when ρ_n = g(n)/n eventually. -/
theorem guard_dominates (hr : Tendsto ρ atTop (𝓝[>] 0)) :
    Tendsto (fun i => guard (ρ i) ^ 2 / ρ i) atTop atTop := by
  apply (guard_limit hr).inv_tendsto_nhdsGT_zero.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hr).2] with i hi
  have h : 0 < guard (ρ i) := rpow_pos_of_pos hi _
  change (guard (ρ i))⁻¹ = _
  exact (eq_div_iff (show ρ i ≠ 0 from ne_of_gt hi)).mpr (by
    calc
      _ = (guard (ρ i))⁻¹ * (guard (ρ i)) ^ 3 := by rw [guard_cube (le_of_lt hi)]
      _ = _ := by field_simp)

theorem eventual_rate_of_analytic (hr : Tendsto ρ atTop (𝓝[>] 0))
    {q : ℝ → ℝ} {t τ s : ℝ} (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hτ : |τ| = 1) (hs : |s| = 1)
    (hside : GermSide (fun x => excess t x (q x)) τ s) :
    ∀ᶠ i in atTop, guard (ρ i) / 2 ≤
      s * ((t + slow (ρ i) ^ 2 + τ * guard (ρ i)) * bits (q (slow (ρ i))) - t) := by
  apply eventual_signed_rate hq hq₀ hτ hs hside (slow_limit hr) _ _ (guard_below_powers hr)
  · filter_upwards [(time_limit hr).eventually (eventually_gt_atTop 0)] with i hi
    exact inv_pos.mpr hi
  · filter_upwards [(tendsto_nhdsWithin_iff.mp (guard_limit hr)).2] with i hi
    exact le_of_lt hi

end CriticalPartners
