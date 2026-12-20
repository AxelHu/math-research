import SpectralThresholds.Divergence
import SpectralThresholds.Critical

/-! Capping the rare levels leaves every divergent weighted series divergent,
provided the weight is at least one. -/

noncomputable section
namespace SpectralThresholds
open Filter
open scoped Topology

theorem capped_diverges {a d : ℕ → ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (ha : ∀ k, 1 ≤ a k) (h : ¬ Summable (fun k => a k * d k)) :
    ¬ Summable (fun k => a k * min c (d k / C)) := by
  intro hsum
  have ht : ∀ᶠ k in atTop, a k * min c (d k / C) < c :=
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hc)
  apply h
  apply (hsum.mul_left C).congr_atTop
  filter_upwards [ht] with k hk
  have hd : d k / C < c := by
    by_contra! hge
    rw [min_eq_left hge] at hk
    exact hk.not_ge (le_mul_of_one_le_left hc.le (ha k))
  rw [min_eq_right hd.le, mul_left_comm, mul_div_cancel₀ _ hC.ne']

theorem atomic_caps_diverge {s : ℕ → ℝ} (hs : DecreasingFromOne s)
    (hn : ∀ n, 0 ≤ s n) (h0 : Tendsto s atTop (𝓝 0))
    (h : ¬ Summable s) {C : ℝ} (hC : 0 < C) :
    ¬ Summable (fun k : ℕ => min (1/2 : ℝ) ((2:ℝ)^k * drop s k / C)) := by
  have hd := (ordinary_drops hs hn h0).not.mpr h
  have h' := capped_diverges (a := fun _ => (1:ℝ))
    (d := fun k => (2:ℝ)^k * drop s k) hC
    (show (0:ℝ) < 1/2 by norm_num) (fun _ => le_rfl) (by simpa using hd)
  simpa using h'

end SpectralThresholds
