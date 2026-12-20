import SliceOscillations.Entropy.Drift

/-! Summing along each residue class pays for all symbols after the
initial k+1 positions. Each discarded endpoint contributes a nonnegative residual. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Budget

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

open Drift

variable {Q : Type*} [PseudoMetricSpace Q]

theorem shift (f : ℕ → ℝ) (a : ∀ i, 0 ≤ f i) (k n : ℕ) :
    (∑ i ∈ Finset.range n, f i) ≤
      (∑ i ∈ Finset.range k, f i) + ∑ i ∈ Finset.range n, f (k+i) := by
  rw [← Finset.sum_range_add,Nat.add_comm k n,Finset.sum_range_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => a _)

theorem carry (u : ℕ → Q) (k n : ℕ) {δ : ℝ} (a : 0 < δ) :
    (∑ i ∈ Finset.range n, Drift.carry u k δ i) ≤
      ∑ i ∈ Finset.range n, Drift.carry u k δ (k+1+i) := by
  have m := shift (Drift.carry u k δ) (fun i => (bounds u k i a).1) (k+1) n
  rw [Finset.sum_eq_zero (s := Finset.range (k+1))
    (fun _ h => (initial u δ (Finset.mem_range.mp h)).1),zero_add] at m
  exact m

theorem total (u : ℕ → Q) (k n : ℕ) {δ : ℝ} (a : 0 < δ) :
    δ * (∑ i ∈ Finset.range n, cost u k δ i) ≤
      δ * (k+1:ℝ) + ∑ i ∈ Finset.range n, dist (u i) (u (k+1+i)) := by
  have m := shift (cost u k δ) (nonnegative u k δ) (k+1) n
  have e : (∑ i ∈ Finset.range (k+1), cost u k δ i) = (k+1:ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)
      (fun _ h => (initial u δ (Finset.mem_range.mp h)).2)]
    simp
  rw [e] at m
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step u k δ i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith [carry u k n a,mul_le_mul_of_nonneg_left m a.le]

theorem rate (u : ℕ → Q) (k n : ℕ) {δ ρ : ℝ} (a : 0 < δ)
    (b : (k+1:ℝ) ≤ ρ * n / 2)
    (c : (∑ i ∈ Finset.range n, dist (u i) (u (i+(k+1)))) ≤ n * (δ * ρ / 2)) :
    (∑ i ∈ Finset.range n, cost u k δ i) ≤ ρ * n := by
  have m := total u k n a
  simp only [Nat.add_comm (k+1)] at m
  apply le_of_mul_le_mul_left _ a
  linarith [mul_le_mul_of_nonneg_left b a.le]

end SliceOscillations.Entropy.Budget
