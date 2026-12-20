import SliceOscillations.Averages.Transfer
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Finite comparison of averages. Vanishing mean absolute distance
passes through every continuous test on a common compact interval. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.AverageBound

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal

theorem absolute (u v : ℕ → ℝ) (n : ℕ) :
    |avg u n - avg v n| ≤ avg (fun k => |u k - v k|) n := by
  unfold avg
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem affine {u v : ℕ → ℝ} {a b : ℝ} (h : ∀ k, u k ≤ a + b * v k)
    {n : ℕ} (p : 0 < n) : avg u n ≤ a + b * avg v n := by
  unfold avg
  have e := Finset.sum_le_sum (s := Finset.range n) (fun k _ => h k)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum] at e
  have q := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [mul_add,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0),mul_left_comm _ b] at q
  exact q

theorem uniform {u v : ℕ → ℝ} {a : ℝ} (h : ∀ k, |u k - v k| ≤ a)
    {n : ℕ} (p : 0 < n) : |avg u n - avg v n| ≤ a := by
  have b : ∀ k, |u k - v k| ≤ a + 0 * u k := by simp only [zero_mul,add_zero]; exact h
  exact (absolute _ _ _).trans (by simpa using affine b p)

theorem modulus {φ : ℝ → ℝ} (c : Continuous φ) (B : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ M : ℝ, ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 B, |φ x - φ y| ≤ ε + M * |x-y| := by
  let K := Icc 0 B
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := K) c.continuousOn) ε p
  let f : C(K,ℝ) := ⟨fun z => φ z, c.comp continuous_subtype_val⟩
  refine ⟨(2 * ‖f‖)/δ,?_⟩
  intro x hx y hy
  by_cases close : |x-y| < δ
  · have lt := u x hx y hy (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at lt
    exact lt.le.trans (le_add_of_nonneg_right (by positivity))
  have a : |φ x| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨x,hx⟩
  have b : |φ y| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨y,hy⟩
  have low := mul_le_mul_of_nonneg_left (not_lt.mp close) (by positivity : 0 ≤ 2*‖f‖/δ)
  rw [div_mul_cancel₀ _ hδ.ne'] at low
  linarith [abs_sub (φ x) (φ y)]

theorem continuous {u v : ℕ → ℝ} {B : ℝ}
    (a : ∀ k, u k ∈ Icc 0 B) (b : ∀ k, v k ∈ Icc 0 B)
    (d : Tendsto (avg (fun n => |u n - v n|)) atTop (𝓝 0)) {φ : ℝ → ℝ}
    (c : Continuous φ) :
    Tendsto (avg (fun k => |φ (u k)-φ (v k)|)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨M,h⟩ := modulus c B (half_pos p)
  have lim := (d.const_mul M).const_add (ε/2)
  rw [mul_zero,add_zero] at lim
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds (half_lt_self p))] with n hn l
  have z : 0 ≤ avg (fun k => |φ (u k)-φ (v k)|) n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  exact (affine (fun k => h _ (a k) _ (b k)) hn).trans_lt l

theorem pass {u v : ℕ → ℝ} {L : ℝ}
    (d : Tendsto (avg (fun n => |u n - v n|)) atTop (𝓝 0))
    (t : Tendsto (avg v) atTop (𝓝 L)) : Tendsto (avg u) atTop (𝓝 L) := by
  have diff : Tendsto (fun n => avg u n - avg v n) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ d
    intro n
    rw [Real.norm_eq_abs]
    exact absolute _ _ _
  simpa only [sub_add_cancel,zero_add] using diff.add t

end SliceOscillations.Distribution.AverageBound
