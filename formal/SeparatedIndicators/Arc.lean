import SeparatedIndicators.Dirichlet

/-! The unconstrained quadratic arc, its minimum and exact sum. -/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

def arc (n : ℕ) (δ : ℝ) (i : ℕ) := δ*i*((n:ℝ)-i)/2

theorem arc_bending (n : ℕ) (δ : ℝ) {i : ℕ} (hi : 0 < i) :
    laplace (arc n δ) i = δ := by
  unfold laplace arc
  rw [Nat.cast_sub hi]
  push_cast
  ring

theorem arc_minimum {n : ℕ} {δ h : ℝ} {v : ℕ → ℝ}
    (hv0 : v 0 = 0) (hvn : v n = 0) (hv : ∀ i ≤ n, v i ≤ h) :
    action n δ h (arc n δ) ≤ action n δ h v := by
  have hz : arc n δ 0 = 0 := by simp [arc]
  have hn : arc n δ n = 0 := by simp [arc]
  exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))).trans
    (action_minimum hz hn hv0 hvn hv (fun _ hi _ => Or.inl (arc_bending n δ hi)))

theorem sum_arc (n : ℕ) (δ : ℝ) :
    ∑ i ∈ range n, arc n δ (i+1) = δ*n*((n:ℝ)^2-1)/12 := by
  let F := fun i : ℕ => δ*i*((i:ℝ)+1)*(3*n-2*i-1)/12
  have h : (∑ i ∈ range n, arc n δ (i+1)) =
      ∑ i ∈ range n, (F (i+1)-F i) := by
    apply sum_congr rfl
    intro i _
    unfold arc F
    push_cast
    ring
  rw [h,sum_range_sub]
  unfold F
  push_cast
  ring

theorem arc_value (n : ℕ) (δ h : ℝ) :
    action n δ h (arc n δ) = 2*δ*n*h-δ^2*n*((n:ℝ)^2-1)/12 := by
  have hz : arc n δ 0 = 0 := by simp [arc]
  have hn : arc n δ n = 0 := by simp [arc]
  rw [action,sum_add_distrib,dirichlet hz hn]
  simp only [arc_bending n δ (Nat.succ_pos _),← sum_mul,← mul_sum,sum_sub_distrib,
    sum_arc,sum_const,card_range,nsmul_eq_mul]
  ring

end SeparatedIndicators.Obstacle
