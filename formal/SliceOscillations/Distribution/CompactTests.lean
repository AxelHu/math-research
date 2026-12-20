import SliceOscillations.Distribution.Shift

/-! Comparison for compact metric observations, with the distance
bounded by an additive error. Summing over finitely many lags preserves
vanishing mean absolute error. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.CompactTests

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal

variable {X : Type*} [MetricSpace X]

theorem estimate {K : Set X} (k : IsCompact K) {φ : X → ℝ} (c : Continuous φ)
    {ε : ℝ} (p : 0 < ε) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ y ∈ K, ∀ e : ℝ, dist x y ≤ e → |φ x - φ y| ≤ ε + M * e := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp k
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous c.continuousOn) ε p
  let f : C(K,ℝ) := ⟨fun z => φ z,c.comp continuous_subtype_val⟩
  refine ⟨(2 * ‖f‖)/δ,?_⟩
  intro x hx y hy e d
  have nn := dist_nonneg.trans d
  by_cases small : e < δ
  · have lt := u x hx y hy (d.trans_lt small)
    rw [Real.dist_eq] at lt
    exact lt.le.trans (le_add_of_nonneg_right (by positivity))
  have b (z : X) (hz : z ∈ K) : |φ z| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨z,hz⟩
  have low := mul_le_mul_of_nonneg_left (not_lt.mp small) (by positivity : 0 ≤ 2*‖f‖/δ)
  rw [div_mul_cancel₀ _ hδ.ne'] at low
  linarith [b x hx,b y hy,abs_sub (φ x) (φ y)]

theorem pass {K : Set X} (k : IsCompact K) {φ : X → ℝ} (c : Continuous φ)
    {x y : ℕ → X} {e : ℕ → ℝ} (a : ∀ i, x i ∈ K) (b : ∀ i, y i ∈ K)
    (d : ∀ i, dist (x i) (y i) ≤ e i) (lim : Tendsto (avg e) atTop (𝓝 0)) :
    Tendsto (avg (fun i => |φ (x i) - φ (y i)|)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨M,h⟩ := estimate k c (half_pos p)
  have t := (lim.const_mul M).const_add (ε/2)
  rw [mul_zero,add_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds (half_lt_self p))] with n hn l
  have z : 0 ≤ avg (fun i => |φ (x i) - φ (y i)|) n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  exact (AverageBound.affine (fun i => h _ (a i) _ (b i) _ (d i)) hn).trans_lt l

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Tendsto (avg (f i)) atTop (𝓝 0)) :
    Tendsto (avg (fun j => ∑ i ∈ s, f i j)) atTop (𝓝 0) := by
  have t := tendsto_finset_sum (f := fun i => avg (f i)) (a := fun _ => 0) s h
  rw [Finset.sum_const_zero] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  unfold avg
  rw [← Finset.mul_sum,Finset.sum_comm]

end SliceOscillations.Distribution.CompactTests
