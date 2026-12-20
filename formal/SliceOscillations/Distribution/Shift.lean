import SliceOscillations.Distribution.AverageBound

/-! Deleting a fixed finite prefix preserves every finite Cesàro
limit. The two directions will be used for time windows and for
inverse branches. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Shift

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal

theorem split (u : ℕ → ℝ) (k n : ℕ) (p : 0 < n) :
    avg u (n+k) = (n:ℝ) / (n+k) * avg (fun i => u (i+k)) n +
      (∑ j ∈ Finset.range k, u j) / ((↑(n+k : ℕ)) : ℝ) := by
  have e : (∑ i ∈ Finset.range (n+k), u i) =
      (∑ j ∈ Finset.range k, u j) + ∑ i ∈ Finset.range n, u (i+k) := by
    rw [Nat.add_comm n k,Finset.sum_range_add]
    simp only [Nat.add_comm k]
  unfold avg
  rw [e,Nat.cast_add]
  field_simp
  ring

theorem iff (u : ℕ → ℝ) (k : ℕ) (l : ℝ) :
    Tendsto (avg (fun i => u (i+k))) atTop (𝓝 l) ↔ Tendsto (avg u) atTop (𝓝 l) := by
  have f := tendsto_natCast_div_add_atTop (k : ℝ)
  have t := (tendsto_const_div_atTop_nhds_zero_nat
    (∑ j ∈ Finset.range k, u j)).comp (tendsto_add_atTop_nat k)
  conv_rhs => rw [← tendsto_add_atTop_iff_nat k]
  constructor
  · intro h
    have q := (f.mul h).add t
    rw [one_mul,add_zero] at q
    exact q.congr' ((eventually_gt_atTop 0).mono fun n hn => (split u k n hn).symm)
  intro h
  have q := (h.sub t).div f one_ne_zero
  rw [sub_zero,div_one] at q
  refine q.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  change (avg u (n+k) - (∑ j ∈ Finset.range k, u j) / ((↑(n+k : ℕ)) : ℝ)) /
    ((n:ℝ) / (n+k)) = _
  rw [split u k n hn,add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ) / (n+k) ≠ 0)

end SliceOscillations.Distribution.Shift
