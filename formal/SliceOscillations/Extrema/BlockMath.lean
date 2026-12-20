import SliceOscillations.Visits

/-! Overlapping window means change by at most the contribution of
the exposed ends. Fixed finite windows with arbitrarily late starts can
approach the Cesàro mean from below. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.BlockMath

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal Visits.Counting

def block (f : ℕ → ℝ) (s n : ℕ) := avg (fun i => f (i+s)) n

theorem bound {f : ℕ → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) (s n : ℕ) :
    |pieces f s n| ≤ (n:ℝ)*B := by
  have q := Finset.sum_le_sum (s := Finset.range n) (fun i _ => h (i+s))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at q
  exact (Finset.abs_sum_le_sum_abs _ _).trans q

theorem slide {f : ℕ → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) (s m n : ℕ) :
    |block f s n - block f (s+m) n| ≤ (n:ℝ)⁻¹ * (2 * m * B) := by
  have eq : pieces f s n - pieces f (s+m) n = pieces f s m - pieces f (s+n) m := by
    have a := Visits.Counting.split f s n m
    rw [Nat.add_comm n m,Visits.Counting.split f s m n] at a
    linarith
  change |(n:ℝ)⁻¹ * pieces f s n - (n:ℝ)⁻¹ * pieces f (s+m) n| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans ((add_le_add (bound h s m) (bound h (s+n) m)).trans_eq (by ring))

theorem small (B : ℝ) (m : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹ * (2 * m * B) < ε := by
  have t := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have a := t.mul_const (2*(m:ℝ)*B)
  rw [zero_mul] at a
  exact a.eventually (gt_mem_nhds p)

theorem sum_le {f : ℕ → ℝ} {u : ℝ} {n : ℕ} (p : 0 < n) {L : ℕ}
    (h : ∀ s ≥ L, block f s n ≤ u) (k : ℕ) :
    pieces f L (n*k) ≤ (n*k:ℕ)*u := by
  induction k with
  | zero => simp [pieces]
  | succ k ih =>
    have t : (n:ℝ)⁻¹ * pieces f (L+n*k) n ≤ u :=
      h (L+n*k) (Nat.le_add_right _ _)
    rw [inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))] at t
    rw [Nat.mul_succ,Visits.Counting.split,Nat.cast_add,add_mul]
    exact add_le_add ih t

end SliceOscillations.Extrema.BlockMath
