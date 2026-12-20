import DependentRotations.WordFrame
import DependentRotations.WeakFixed

/-! The projection of a constant function is a rotated mean. In the
difference of consecutive such projections the earlier prefix cancels
pointwise, so the squared norm uses only one actual block marginal. -/

noncomputable section
namespace DependentRotations.Mixing.StationaryWords

open Finset Mass

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : List α → ℝ} {C : ℝ} {n i j : ℕ}
  (hs : StationaryWords p) (h : WordSource p C) (T : List α → E ≃ₗᵢ[ℝ] E)

theorem projected_mean (hi : i ≤ n) (x : E) :
    (hs.sample h n).avg (frame T i) ((hs.sample h n).pack (fun _ => x)) =
      adjMean (marginal p i) (wordOp T i) x := by
  simp only [Mass.avg, Mass.read_pack]
  exact hs.mean_take hi (fun w => (T w).symm x)

theorem constant_projection [CompleteSpace E] (hi : i ≤ n) (x : E) :
    ((hs.sample h n).common (frame T i)).starProjection
        ((hs.sample h n).pack (fun _ => x)) =
      (hs.sample h n).lift (frame T i) (adjMean (marginal p i) (wordOp T i) x) := by
  rw [Mass.common_projection, hs.projected_mean h T hi]

theorem lift_increments (hT : OutsideFirst T) (hij : i ≤ j) (hj : j ≤ n) (x y : E) :
    ‖(hs.sample h n).lift (frame T j) x -
      (hs.sample h n).lift (frame T i) y‖ ^ 2 =
      cost (wordOp T (j-i)) (marginal p (j-i)) x y := by
  let P := hs.sample h n
  rw [P.sq_read (frame T i)]
  have ha := hs.mean_block
    (show i + (j-i) ≤ n by rw [Nat.add_sub_of_le hij]; exact hj)
    (fun l => ‖T l x - y‖ ^ 2)
  refine Eq.trans ?_ ha
  refine sum_congr rfl fun w _ => ?_
  rw [Mass.read_sub, Mass.read_lift, read_between P T hT hij, Mass.read_lift]
  rfl

theorem projection_step [CompleteSpace E] (hT : OutsideFirst T)
    (b : ℕ) (hb : b*(i+1) ≤ n) (x : E) :
    cost (blockOp T b 1) (blockWeight p b 1)
        (prefixMean (blockWeight p b) (blockOp T b) (i+1) x)
        (prefixMean (blockWeight p b) (blockOp T b) i x) =
    ‖((hs.sample h n).common (frame T (b*(i+1)))).starProjection
        ((hs.sample h n).pack (fun _ => x)) -
      ((hs.sample h n).common (frame T (b*i))).starProjection
        ((hs.sample h n).pack (fun _ => x))‖ ^ 2 := by
  have hi := Nat.mul_le_mul_left b (Nat.le_succ i)
  rw [hs.constant_projection h T hb, hs.constant_projection h T (hi.trans hb),
    hs.lift_increments h T hT hi hb]
  have hd : b * (i+1) - b*i = b*1 := by rw [Nat.mul_add, Nat.add_sub_cancel_left]
  rw [hd]
  rfl

end DependentRotations.Mixing.StationaryWords
