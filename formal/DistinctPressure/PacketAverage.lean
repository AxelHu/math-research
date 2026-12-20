import DistinctPressure.PacketShift
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Averaging the information from a prefix

The error in a fixed prefix comparison need not tend to zero.
The same absolute constant must work for all prefix lengths.
-/
noncomputable section

namespace DistinctPressure.Profile
open Finset Filter
open scoped Topology

def avg (u : ℕ → ℝ) (N : ℕ) : ℝ := (N : ℝ)⁻¹ * ∑ i ∈ range N, u i

lemma avg_dist {f g : ℕ → ℝ} {C : ℝ} (h : ∀ i, |f i - g i| ≤ C)
    {N : ℕ} (hn : 0 < N) :
    |avg f N - avg g N| ≤ C := by
  have hn' : (0 : ℝ) < N := by positivity
  rw [avg, avg, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn')]
  have hsum : |∑ i ∈ range N, (f i - g i)| ≤ N * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [nsmul_eq_mul] using
      (sum_le_sum (s := range N) fun i _ => h i)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn'.le)).trans_eq
    (inv_mul_cancel_left₀ hn'.ne' C)

lemma Grid.approx {H : ℕ → ℝ} (h : Grid H) (r : Loss) :
    ∀ᶠ N : ℕ in atTop, |avg (r.gain H) N - r.mean * (H N / N)| ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop
    ⌈r.remainder (H 0)⌉₊] with N hn hlarge
  have hn' : (0 : ℝ) < N := by positivity
  have hsum := (r.sum_error h N).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge))
  have haux : avg (r.gain H) N - r.mean * (H N / N) =
      (∑ v ∈ range N, r.gain H v - r.mean * H N) / N := by
    unfold avg
    ring
  rw [haux, abs_div, abs_of_pos hn', div_le_iff₀ hn', one_mul]
  exact hsum

/-- The input compares measured dyadic information with the delayed
entropy difference. The full point is approached only for fixed j. -/
structure Prefix (H : ℕ → ℝ) (I χ C : ℝ) (j : ℕ) where
  loss : Loss
  mean : |loss.mean - j * χ| ≤ C
  info : ℕ → ℝ
  limit : Tendsto info atTop (𝓝 (j * I))
  distortion : ∀ v, |info v - loss.gain H v| ≤ C

variable {H : ℕ → ℝ} {I χ C : ℝ} {j : ℕ}

theorem Prefix.compare (p : Prefix H I χ C j) (h : Grid H) :
    ∀ᶠ N : ℕ in atTop, |j * I - p.loss.mean * (H N / N)| ≤ C + 2 := by
  have hc : Tendsto (avg p.info) atTop (𝓝 (j * I)) := p.limit.cesaro
  filter_upwards [eventually_gt_atTop (0 : ℕ), h.approx p.loss,
    (Metric.tendsto_nhds.mp hc 1 one_pos)] with N hn he he'
  rw [Real.dist_eq] at he'
  have hmid := avg_dist p.distortion hn
  refine (abs_sub_le _ (avg p.info N) _).trans ?_
  rw [abs_sub_comm (j * I)]
  have hb := (abs_sub_le (avg p.info N) (avg (p.loss.gain H) N) _).trans
    (add_le_add hmid he)
  linarith only [he', hb]

theorem Grid.rate_range (h : Grid H) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ H N / N ∧ H N / N ≤ 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop
    ⌈H 0⌉₊] with N hn hlarge
  have hval := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge)
  have hn' : (0 : ℝ) < N := by positivity
  exact ⟨div_nonneg (h.nonneg.trans (h.mono (Nat.zero_le _))) hn'.le,
    (div_le_iff₀ hn').mpr (by linarith only [h.initial N, hval])⟩

theorem Prefix.uniform (p : Prefix H I χ C j) (h : Grid H) :
    ∀ᶠ N : ℕ in atTop, j * |I - χ * (H N / N)| ≤ 3 * C + 2 := by
  filter_upwards [p.compare h, h.rate_range] with N he hr
  have hm : |(p.loss.mean - j * χ) * (H N / N)| ≤ C * 2 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul p.mean hr.2 hr.1 ((abs_nonneg _).trans p.mean)
  rw [← abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j), ← abs_mul]
  have hi : (j : ℝ) * (I - χ * (H N / N)) =
      j * I - p.loss.mean * (H N / N) + (p.loss.mean - j * χ) * (H N / N) := by ring
  rw [hi]
  exact (abs_add_le _ _).trans ((add_le_add he hm).trans_eq (by ring))

end DistinctPressure.Profile
