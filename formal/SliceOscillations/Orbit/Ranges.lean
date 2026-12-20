import SliceOscillations.Distribution.Windows

/-! A nonnegative mean error on a prefix controls every shifted
block inside that prefix. Summing over a fixed number of lags preserves uniformity. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Ranges

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Distribution Averages.Maximal

theorem segment {e : ℕ → ℝ} (p : ∀ i, 0 ≤ e i) {k n A : ℕ}
    (h : k+n ≤ (A+1)*n) (q : 0 < n) :
    avg (fun i => e (i+k)) n ≤ ((A:ℝ)+1) * avg e ((A+1)*n) := by
  have u : (∑ i ∈ Finset.range n, e (i+k)) ≤ ∑ i ∈ Finset.range ((A+1)*n), e i := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun _ _ _ => p _))
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm k]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => p _)
  rw [avg,avg,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,
    mul_inv_rev,mul_comm ((n:ℝ)⁻¹) (((A:ℝ)+1)⁻¹),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_left u (by positivity)

variable {d : ℕ}

def span (l : Fin d → ℕ) (s : ℕ) (e : ℕ → ℝ) (i : ℕ) := ∑ j, e (i+s+l j)

theorem bound {e : ℕ → ℝ} (p : ∀ i, 0 ≤ e i) {s n A : ℕ}
    {l : Fin d → ℕ} (h : ∀ j, s+l j ≤ A*n) (q : 0 < n) :
    avg (span l s e) n ≤ (d:ℝ) * (((A:ℝ)+1) * avg e ((A+1)*n)) := by
  have u : avg (span l s e) n = ∑ j, avg (fun i => e (i+(s+l j))) n := by
    unfold avg span
    simp only [Nat.add_assoc,← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [u]
  have v := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => segment p (show (s+l j)+n ≤ (A+1)*n by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (h j) n) q)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using v

theorem large (A : ℕ) : Tendsto (fun n => (A+1)*n) atTop atTop := by
  apply Filter.tendsto_atTop_mono (f := id) _ tendsto_id
  intro n
  exact Nat.le_mul_of_pos_left n (Nat.succ_pos _)

end SliceOscillations.Orbit.Ranges
