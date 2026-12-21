import ConformalFibres.BallMass

/-! Interpolate estimates on an arbitrary positive null sequence of
radii, allowing a different finite starting scale at each source point. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem first_crossing {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    {N : ℕ} {s : ℝ≥0∞} (hs : 0 < s) (hs' : s ≤ r N) :
    ∃ n, N ≤ n ∧ s ≤ r n ∧ r (n + 1) < s := by
  classical
  have ha : ∃ n, N ≤ n ∧ r (n + 1) < s := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hs))
    exact ⟨max N m, le_max_left _ _, hm _ (by omega)⟩
  have hmin := Nat.find_spec ha
  refine ⟨Nat.find ha, hmin.1, ?_, hmin.2⟩
  by_cases heq : Nat.find ha = N
  · rwa [heq]
  · have hprev := Nat.find_min ha (m := Nat.find ha - 1) (by omega)
    have hle : N ≤ Nat.find ha - 1 := by omega
    have hsucc : Nat.find ha - 1 + 1 = Nat.find ha := by omega
    rw [hsucc] at hprev
    exact not_lt.mp (fun h => hprev ⟨hle, h⟩)

theorem all_small_radii {μ : Measure X} {x : X} {t : ℝ≥0}
    {r : ℕ → ℝ≥0∞} (hpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0))
    (hx : ∀ᶠ j in atTop, μ (closedEBall x (r j)) ≤ r (j + 1) ^ (t : ℝ)) :
    ∃ n : ℕ, ∀ s : ℝ≥0∞, s ≤ ((n : ℝ≥0∞) + 1)⁻¹ →
      μ (closedEBall x s) ≤ s ^ (t : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_inv_nat_nhds_zero.eventually
    (gt_mem_nhds (hpos N))).exists
  have hcut : ((n : ℝ≥0∞) + 1)⁻¹ ≤ r N :=
    (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le
  refine ⟨n, ?_⟩
  intro s hs
  rcases eq_or_lt_of_le (zero_le s) with h₀ | h₀
  · subst s
    have hlim := (hr.comp (tendsto_add_atTop_nat 1)).ennrpow_const (t : ℝ)
    apply ge_of_tendsto hlim
    exact hx.mono (fun j hj =>
      (measure_mono (closedEBall_subset_closedEBall (hpos j).le)).trans hj)
  obtain ⟨j, hj, hj', hj''⟩ := first_crossing hr h₀ (hs.trans hcut)
  exact (measure_mono (closedEBall_subset_closedEBall hj')).trans
    ((hN j hj).trans (ENNReal.rpow_le_rpow hj''.le (by positivity)))

end ConformalFibres
