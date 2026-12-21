import ReflectedPins.Smooth

/-! Control of all unsmoothed reversed columns by the original row budgets. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j u k N K v : ℕ} {q E δ ε T : ℝ} (D : Band n p q E)

def loss (u j : ℕ) := max (D.α (u-j)-D.c u) 0
def line (u : ℕ) := ∑ j ∈ range (u+1), D.P j * D.loss u j
def poor (T : ℝ) := (range n).filter fun j => T < D.line j

theorem loss_nn (u j : ℕ) : 0 ≤ D.loss u j := le_max_right _ _

theorem loss_le (u j : ℕ) : D.loss u j ≤ p :=
  max_le (by linarith only [(D.unit (u-j)).2,(D.cost u).1]) (Nat.cast_nonneg _)

theorem line_nn (u : ℕ) : 0 ≤ D.line u :=
  sum_nonneg fun _ _ => mul_nonneg (D.activity _).1 (D.loss_nn _ _)

theorem line_matrix (hu : u < n) :
    D.line u = ∑ j ∈ range n, if j ≤ u then D.P j*D.loss u j else 0 := by
  have he : (range n).filter (fun j => j ≤ u) = range (u+1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,he]
  rfl

theorem line_cost (hj : j < n) :
    (∑ u ∈ range n, if j ≤ u then D.P j*D.loss u j else 0) ≤ 2*E := by
  have he : (range n).filter (fun u => j ≤ u) = Ico j n := by
    ext u
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [←sum_filter,he,sum_Ico_eq_sum_range]
  have hh : (∑ u ∈ range (n-j), D.P j*D.loss (j+u) j) ≤ 2*E := by
    rw [←mul_sum]
    rcases D.binary j with hp|hp
    · rw [hp,zero_mul]
      linarith only [D.size]
    · rw [hp,one_mul]
      simpa only [loss,Nat.add_sub_cancel_left] using D.row j hj hp
  simpa only [Nat.add_comm j] using hh

theorem total_lines : (∑ u ∈ range n, D.line u) ≤ 2*E*n := by
  calc
    _ = (∑ u ∈ range n, ∑ j ∈ range n, if j ≤ u then D.P j*D.loss u j else 0) :=
      sum_congr rfl fun _ hu => D.line_matrix (mem_range.mp hu)
    _ = (∑ j ∈ range n, ∑ u ∈ range n, if j ≤ u then D.P j*D.loss u j else 0) :=
      sum_comm
    _ ≤ ∑ _ ∈ range n, 2*E := sum_le_sum fun _ hj => D.line_cost (mem_range.mp hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem poor_count (ht : 0 < T) : ((D.poor T).card:ℝ) ≤ 2*E*n/T := by
  apply (le_div_iff₀ ht).mpr
  have hh : (∑ _ ∈ D.poor T, T) ≤ ∑ i ∈ D.poor T, D.line i :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => D.line_nn _)).trans D.total_lines)

end Band

end Shear

end ReflectedPins
