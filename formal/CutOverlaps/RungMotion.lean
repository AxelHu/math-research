import CutOverlaps.RungBoard

/-! The pointwise amount assigned to one relative scale
does not refer to a particular relative shift or to the
second point of a pair. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer.Board

variable {K : Type*} [Fintype K] {p : Law (Space K)} (q : Board p)

def motion (x : Space K) := q.read.motion (q.image x)

def chargeAt (s : ℕ) (x : Space K) :=
  cap (width K) s q.b * extent K + 32 * reserve (width K) s q.b q.T (q.motion x)

theorem motion_nn (x : Space K) (k : ℕ) : 0 ≤ q.motion x k := q.read.nn _ _

theorem charge_nn (s : ℕ) (x : Space K) : 0 ≤ q.chargeAt s x :=
  add_nonneg (mul_nonneg (cap_nn _ _ _) (extent_nn K))
    (mul_nonneg (by norm_num) (reserve_nn _ _ _ _ (q.motion_nn x)))

theorem early (s : ℕ) (early : s ≤ q.b + width K) (i j : Fin p.size) :
    (2:ℝ)^s * dist (q.image (p.value i)) (q.image (p.value j)) ≤
      q.chargeAt s (p.value i) := by
  obtain ⟨θ,h⟩ := q.coarse
  have small := ((Dyadic.euclidean K).three θ).small q.b _ _ (h i j)
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 32)
      (reserve_nn (width K) s q.b q.T (q.motion_nn (p.value i)))))
  rw [cap,if_pos early,ratio,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^q.b)).mpr
  linarith only [mul_le_mul_of_nonneg_left
    (show (2:ℝ)^q.b * dist (q.image (p.value i)) (q.image (p.value j)) ≤ extent K from small)
    (by positivity : 0 ≤ (2:ℝ)^s)]

end CutOverlaps.Dictionary.Transfer.Board
