import CutOverlaps.ScaleWindow

/-! A reference point is enough to choose a common target.
The reference need not come from the same derivative annulus. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Phase Amplitude

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {Z : Set 𝕜} {n v j k L M : ℕ} {x y z : 𝕜} {V C t : ℝ}
    {d : Distortion.Data g Z} {W : Word A n} {F : 𝕜 → 𝕜}

def target (g : A → 𝕜 → 𝕜) (W : Word A n) (F : 𝕜 → 𝕜) (v : ℕ) (y : 𝕜) :=
  (2:𝕜)^v * (F y / deriv (product g W) y)

theorem Window.move (h : Window d x W F V C t j L k M) (le : v ≤ j)
    (hy : y ∈ Z) (hz : z ∈ Z) (close : dist y z ≤ period L) :
    ‖target g W F v y - target g W F v z‖ ≤
      C*(C+C^2)*period (j-v)*period L := by
  have nn := zero_le_one.trans h.constants.big
  have pp := (period_pos L).le
  apply target_diff nn h.pos pp (h.inverse hy) (h.inverse hz) (h.shifted le hz).2
  · have a := (h.estimates.variation z hz y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left close nn) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left a (mul_nonneg (norm_nonneg _) h.pos)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h.center le).2 (mul_nonneg nn pp)).trans_eq (by ring)
  have p := d.derivatives n (extend W) hz hy
  exact p.error.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h.constants.loss close dist_nonneg nn) (norm_nonneg _))

theorem cost_bounds (big : 1 ≤ C) :
    multiplier C ≤ finalCost C ∧ C*remainder C + C*(C+C^2) ≤ finalCost C := by
  have nn := zero_le_one.trans big
  unfold finalCost remainder multiplier
  exact ⟨le_add_of_nonneg_left (by positivity),le_add_of_nonneg_right (by positivity)⟩

end CutOverlaps.TestGeometry
