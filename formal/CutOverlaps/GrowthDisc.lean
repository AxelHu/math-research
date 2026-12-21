import CutOverlaps.LocalZeros
import CutOverlaps.PeakChain

/-! Compare the pointwise bounds with a global majorant M,
allowing the witnessing point to move by radius r. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Zeros

variable {f : ℂ → ℂ} {w c z : ℂ} {r M : ℝ} {n : ℕ} {S : Finset ℂ}

def PointBounds (f : ℂ → ℂ) (M r : ℝ) (n : ℕ) (S : Finset ℂ) (z : ℂ) :=
  ∀ t ∈ Ioc (0:ℝ) r, (∀ w ∈ S, t < dist z w) →
    M * t^(8*n) ≤ (2:ℝ)^(8*n) * ‖f z‖ ∧
    t * ‖deriv f z / f z‖ ≤ (8:ℝ)*n

theorem Protected.at_peak (guard : Protected f c r n S)
    (small : 8*r ≤ 1) (positive : 0 < n) (peak : M ≤ (2:ℝ)^n * ‖f c‖)
    (near : z ∈ closedBall c (2*r)) : PointBounds f M r n S z := by
  intro t ht away
  obtain ⟨_,a,b⟩ := guard z near t ht away
  have tpos := ht.1
  have upper : t ≤ 1 := ht.2.trans (by linarith only [small])
  constructor
  · calc
      _ ≤ ((2:ℝ)^n * ‖f c‖) * t^n :=
        mul_le_mul peak (pow_le_pow_of_le_one tpos.le upper (by omega)) (by positivity) (by positivity)
      _ ≤ (2:ℝ)^n * ((2:ℝ)^(2*(n+1)) * ‖f z‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left a (by positivity)
      _ ≤ _ := by
        rw [←mul_assoc,←pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _)
  · have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt positive
    push_cast at b
    linarith only [b,h]

theorem disc_at_peak {J : Set ℂ} (pos : 0 < r) (small : 8*r ≤ 1)
    (room : closedBall w (33*r) ⊆ J) (bounds : Bounded J f M)
    (positive : 0 < n) (peak : Peak f M r w n) :
    ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ z ∈ ball w r, PointBounds f M r n S z := by
  obtain ⟨c,hc,rank⟩ := peak
  have sub : closedBall c (32*r) ⊆ J := by
    intro z hz
    apply room
    exact mem_closedBall.mpr ((dist_triangle _ c _).trans
      (by linarith only [mem_closedBall.mp hz,mem_closedBall.mp hc]))
  have live : f c ≠ 0 := by
    intro zero
    rw [zero,norm_zero,mul_zero] at rank
    exact bounds.pos.not_ge rank
  obtain ⟨S,size,h⟩ := local_zeros pos small (bounds.smooth.mono sub) live
    (fun y hy => (bounds.bound y (sub hy)).trans rank)
  refine ⟨S,size,?_⟩
  intro z hz
  have near : z ∈ closedBall c (2*r) :=
    mem_closedBall.mpr ((dist_triangle z w c).trans
      (by linarith only [mem_ball.mp hz,mem_closedBall.mp hc,dist_comm w c]))
  exact h.at_peak small positive rank near

end CutOverlaps.Zeros
