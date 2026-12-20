import SeparatedIndicators.Box

/-!
Finite tridiagonal obstacle identities. The field at index i uses
the multipliers at i and i+1. The two endpoint multipliers vanish.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

def field (B : ℕ → ℝ) (t : ℝ) (α : ℕ → ℝ) (i : ℕ) :=
  B i - α i + t*α (i+1)

def energy (n : ℕ) (B : ℕ → ℝ) (t : ℝ) (α : ℕ → ℝ) :=
  ∑ i ∈ range n, (field B t α i)^2

theorem boundary_sum {n : ℕ} (f : ℕ → ℝ) (h : f 0 = f n) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
  have he : (∑ i ∈ range n, f (i+1)) + f 0 = (∑ i ∈ range n, f i) + f n := by
    rw [← sum_range_succ',sum_range_succ]
  rw [h] at he
  exact add_right_cancel he

theorem by_parts {n : ℕ} {α : ℕ → ℝ} (z : ℕ → ℝ) (t : ℝ)
    (hz : α 0 = 0) (hn : α n = 0) :
    ∑ i ∈ range n, z i*(t*α (i+1)-α i) =
    ∑ i ∈ range n, α (i+1)*(t*z i-z (i+1)) := by
  have h := boundary_sum (n := n) (fun i => z i*α i) (by simp [hz,hn])
  simp only [mul_sub,sum_sub_distrib]
  rw [← h]
  congr 1
  · exact sum_congr rfl (fun i _ => by ring)
  · exact sum_congr rfl (fun i _ => by ring)

theorem split_energy {n : ℕ} {α : ℕ → ℝ} (t : ℝ)
    (hz : α 0 = 0) (hn : α n = 0) :
    ∑ i ∈ range n, (t*α (i+1)-α i)^2 =
      t*(∑ i ∈ range n, (α (i+1)-α i)^2) +
      (1-t)^2*(∑ i ∈ range n, (α (i+1))^2) := by
  have h := boundary_sum (n := n) (fun i => (α i)^2) (by simp [hz,hn])
  simp only [residual_split,sum_add_distrib,← mul_sum,sum_sub_distrib]
  rw [← h]
  ring

theorem gain {n : ℕ} {α : ℕ → ℝ} (B : ℕ → ℝ) (t : ℝ)
    (hz : α 0 = 0) (hn : α n = 0) :
    (∑ i ∈ range n, (B i)^2) - energy n B t α =
      2*(∑ i ∈ range n, α (i+1)*(B (i+1)-t*B i)) -
      t*(∑ i ∈ range n, (α (i+1)-α i)^2) -
      (1-t)^2*(∑ i ∈ range n, (α (i+1))^2) := by
  have hu : (∑ i ∈ range n, (B i)^2) - energy n B t α =
      -2*(∑ i ∈ range n, B i*(t*α (i+1)-α i)) -
        ∑ i ∈ range n, (t*α (i+1)-α i)^2 := by
    rw [energy,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by unfold field; ring)
  rw [hu,by_parts B t hz hn,split_energy t hz hn]
  have he : (∑ i ∈ range n, α (i+1)*(B (i+1)-t*B i)) =
      -(∑ i ∈ range n, α (i+1)*(t*B i-B (i+1))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [he]
  ring

end SeparatedIndicators.Obstacle
