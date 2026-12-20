import SliceOscillations.Extrema.BlockMath

/-! Long individual blocks with late starts approach every value between
a recurrent lower endpoint and the Cesàro mean. The intermediate step
uses the discrete change of one window position. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Crossing

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal Visits.Counting BlockMath

theorem above {f : ℕ → ℝ} {M u : ℝ} (conv : Tendsto (avg f) atTop (𝓝 M))
    (q : u < M) (L : ℕ) {n : ℕ} (p : 0 < n) :
    ∃ s ≥ L, u < block f s n := by
  by_contra! h
  have d : Tendsto (fun k : ℕ => n*k) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => Nat.le_mul_of_pos_left k p) tendsto_id
  have t := ((Distribution.Shift.iff f L M).mpr conv).comp d
  apply q.not_ge
  apply le_of_tendsto t
  filter_upwards [eventually_gt_atTop 0] with k m
  change ((n*k:ℕ):ℝ)⁻¹ * pieces f L (n*k) ≤ u
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < (↑(n*k:ℕ):ℝ))]
  exact BlockMath.sum_le p h k

theorem step {f : ℕ → ℝ} {z ε : ℝ} {L : ℕ}
    (slide : ∀ j, |f j - f (j+1)| < ε)
    (up : z-ε < f L) (down : ∃ i ≥ L, f i < z+ε) :
    ∃ i ≥ L, |f i-z| < ε := by
  classical
  let i := Nat.find down
  have u : L ≤ i ∧ f i < z+ε := Nat.find_spec down
  refine ⟨i,u.1,abs_lt.mpr ⟨?_,by linarith [u.2]⟩⟩
  by_cases e : i = L
  · rw [e]; linarith
  have b : L ≤ i-1 := by omega
  have h : z+ε ≤ f (i-1) := le_of_not_gt fun a =>
    (show i-1 < i by omega).not_ge (Nat.find_min' down ⟨b,a⟩)
  have c := (abs_lt.mp (slide (i-1))).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at c
  linarith

theorem interval {f : ℕ → ℝ} {B M m z ε : ℝ}
    (bound : ∀ i, |f i| ≤ B) (conv : Tendsto (avg f) atTop (𝓝 M))
    (p : 0 < ε) (a : m ≤ z) (b : z ≤ M) {n : ℕ} (q : 0 < n)
    (tiny : (n:ℝ)⁻¹ * (2 * (1:ℕ) * B) < ε)
    (down : ∀ K : ℕ, ∃ i ≥ K, block f i n < m+ε)
    (L : ℕ) : ∃ s ≥ L, |block f s n-z| < ε := by
  obtain ⟨s,d,g⟩ := above conv (by linarith : z-ε < M) L q
  obtain ⟨r,t,h⟩ := down s
  obtain ⟨i,w,v⟩ := step (f := fun j => block f j n) (z := z) (ε := ε)
    (fun j => (BlockMath.slide bound j 1 n).trans_lt tiny) g ⟨r,t,by linarith⟩
  exact ⟨i,d.trans w,v⟩

end SliceOscillations.Extrema.Crossing
