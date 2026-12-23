import CutOverlaps.HistoryMarkerWalk
import Mathlib.Topology.Compactness.Compact

/-! Cesàro averages of bounded walks. A single ultrafilter at infinity
is used for all tests, with no countability restriction. -/

noncomputable section
open Set Filter Topology Module DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def mean (a : ℕ → ℝ) (n : ℕ) := (∑ j ∈ Finset.range n, a j) / (n : ℝ)

theorem mean_const (c : ℝ) {n : ℕ} (pos : 0 < n) : mean (fun _ => c) n = c := by
  rw [mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  exact (Nat.cast_pos.mpr pos).ne'

theorem mean_mono {a b : ℕ → ℝ} (le : ∀ j, a j ≤ b j) (n : ℕ) :
    mean a n ≤ mean b n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => le i) (Nat.cast_nonneg _)

theorem mean_add (a b : ℕ → ℝ) (n : ℕ) :
    mean (fun j => a j + b j) n = mean a n + mean b n := by
  rw [mean,mean,mean,Finset.sum_add_distrib,add_div]

theorem mean_sum [Fintype ι] (p : ι → ℝ) (a : ι → ℕ → ℝ) (n : ℕ) :
    mean (fun j => ∑ i, p i * a i j) n = ∑ i, p i * mean (a i) n := by
  unfold mean
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [←Finset.mul_sum,mul_div_assoc]

theorem mean_shift {a : ℕ → ℝ} {D : ℝ} (bd : ∀ j, a j ∈ Icc 0 D) :
    Tendsto (fun n => mean (fun j => a (j+1)) n - mean a n) atTop (𝓝 0) := by
  have tiny (c : ℝ) : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eq (n : ℕ) : mean (fun j => a (j+1)) n - mean a n = (a n - a 0) / n := by
    have e := (Finset.sum_range_succ' a n).symm.trans (Finset.sum_range_succ a n)
    rw [mean,mean,←sub_div]
    exact congrArg (· / (n : ℝ)) (by linarith only [e])
  simp_rw [eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tiny (-D)) (tiny D) ?_ ?_
  · intro n
    exact div_le_div_of_nonneg_right (by linarith only [(bd n).1,(bd 0).2]) (Nat.cast_nonneg _)
  intro n
  exact div_le_div_of_nonneg_right (by linarith only [(bd n).2,(bd 0).1]) (Nat.cast_nonneg _)

theorem mean_limit (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop)
    {a : ℕ → ℝ} {D : ℝ} (bd : ∀ j, a j ∈ Icc 0 D) :
    ∃ g ∈ Icc 0 D, Tendsto (mean a) U (𝓝 g) := by
  apply isCompact_Icc.ultrafilter_le_nhds (U.map (mean a))
  change Filter.map (mean a) (U : Filter ℕ) ≤ _
  rw [le_principal_iff,Filter.mem_map]
  apply top
  filter_upwards [eventually_gt_atTop 0] with n hn
  change mean a n ∈ Icc 0 D
  exact ⟨(mean_const 0 hn).symm.trans_le (mean_mono (fun j => (bd j).1) n),
    (mean_mono (fun j => (bd j).2) n).trans_eq (mean_const D hn)⟩

end CutOverlaps.History.Markers
