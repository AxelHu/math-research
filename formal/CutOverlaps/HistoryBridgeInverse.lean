import CutOverlaps.HistoryBridgeShape
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Existence of the comparison germ on a fixed real window.
The unfolding of the branch is simultaneous for all the points
of the window, including its endpoints. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}

def inverse (F : ℝ → ℝ) (R : ℝ) := Function.invFunOn F (disk R)

theorem Shape.branch (u : Shape G R K n) (near : K * |y-G 0| < size G * R) :
    inverse G R y ∈ disk R ∧ G (inverse G R y) = y ∧ AnalyticAt ℝ (inverse G R) y := by
  obtain ⟨z,hz,rfl⟩ := u.onto near
  have zmem := Ioo_subset_Icc_self hz
  have hit : inverse G R (G z) = z := u.inj.leftInvOn_invFunOn zmem
  rw [hit]
  refine ⟨zmem,rfl,?_⟩
  have nz := (abs_pos.mp (pos_of_mul_pos_right (u.live.trans_le (u.low z zmem)) u.kpos.le))
  apply (analyticAt_comp_iff_of_deriv_ne_zero (u.hol z zmem) nz).mp
  refine analyticAt_id.congr ?_
  filter_upwards [Icc_mem_nhds hz.1 hz.2] with x hx
  exact (u.inj.leftInvOn_invFunOn hx).symm

theorem near (u : Shape F R K n) (v : Shape G R K n)
    (comp : size F ≤ B * size G) (close : |F 0-G 0| ≤ r * size G)
    (inside : r ≤ R) (room : K*(K*B+1)*r < R) (mem : x ∈ disk r) :
    K * |F x-G 0| < size G * R := by
  have hx := radius.mp mem
  have left := (u.sec (radius.mpr (hx.trans inside)) (center u.pos)).1
  rw [sub_zero] at left
  have step : |F x-F 0| ≤ K * (B * size G) * r :=
    left.trans (mul_le_mul (mul_le_mul_of_nonneg_left comp u.kpos.le) hx (abs_nonneg _)
      (mul_nonneg u.kpos.le (u.live.le.trans comp)))
  have top := (abs_sub_le (F x) (F 0) (G 0)).trans (add_le_add step close)
  refine (mul_le_mul_of_nonneg_left top u.kpos.le).trans_lt ?_
  exact (show K * (K * (B * size G) * r + r * size G) = size G * (K*(K*B+1)*r) by
    ring).trans_lt (mul_lt_mul_of_pos_left room v.live)

theorem radius_choice (p : 0 < R) (k : 1 ≤ K) (b : 1 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ K*(K*B+1)*r < R := by
  have kp := zero_lt_one.trans_le k
  have bp := zero_lt_one.trans_le b
  let T := K*(K*B+1)
  have pos : 0 < T := by unfold T; positivity
  refine ⟨min R (R/T/2),lt_min p (by positivity),min_le_left _ _,?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ pos).mp ((min_le_right _ _).trans_lt (half_lt_self (div_pos p pos)))

end CutOverlaps.History.Scaled
