import CutOverlaps.HistoryBridgeSlope

/-! An output comparison locates a single real inverse branch.
The error after inversion retains the factor measuring the input
secant. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}

def offset (K : ℝ) := K * (ratio K + 3)

theorem align (f : Shape F R K n) (g : Shape G R K n)
    (hu : Input u L) (hv : Input v L) (room : |q| * L ≤ R)
    (err : Tracks F G q u v σ) (small : σ ≤ 1/2)
    (comp : size F ≤ ratio K * size G) :
    |F 0-G 0| ≤ offset K * (|q| * L) * size G := by
  have k := f.kpos.le
  have z := center f.pos
  have a := (f.sec (hu.mem room zero) z).1
  rw [sub_zero,abs_mul] at a
  have b := (g.sec (hv.mem room zero) z).1
  rw [sub_zero,abs_mul] at b
  have U := a.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left comp k)
    (mul_le_mul_of_nonneg_left (hu _ zero) (abs_nonneg _)) (by positivity)
    (mul_nonneg k (f.live.le.trans comp)))
  have V := b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hv _ zero) (abs_nonneg _)) (mul_nonneg k g.live.le))
  have D := (g.gap_bounds hv room).1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv.span (abs_nonneg _)) (mul_nonneg k g.live.le))
  have mid := (err _ zero).trans ((mul_le_of_le_one_left (abs_nonneg _)
    (small.trans (by norm_num))).trans D)
  rw [abs_sub_comm] at U
  refine (abs_sub_le _ (read F q u 0) _).trans ?_
  refine (add_le_add U ((abs_sub_le _ (read G q v 0) _).trans
    (add_le_add mid V))).trans_eq ?_
  unfold offset
  ring

def normalized (H : ℝ → ℝ) (q : ℝ) (x : ℝ) := H (q*x)/q

theorem pull (g : Shape G R K n) (sol : Solution F G H r R M n)
    (hu : Input u L) (hv : Input v L) (room : |q| * L ≤ r) (sub : r ≤ R)
    (err : Tracks F G q u v σ) (nn : 0 ≤ σ) (pos : 0 < |q|)
    (ht : t ∈ seg) :
    |normalized H q (u t)-v t| ≤ K^2 * σ * |gap v| := by
  have bill := (err t ht).trans
    (mul_le_mul_of_nonneg_left (g.gap_bounds hv (room.trans sub)).1 nn)
  have near : |F (q*u t) - G (q*v t)| ≤ (σ*K*(|q| * |gap v|))*size G :=
    bill.trans_eq (by ring)
  have h := invert g sol (hu.mem room ht) (hv.mem (room.trans sub) ht) near
  rw [normalized,div_sub' (abs_pos.mp pos),abs_div,div_le_iff₀ pos]
  exact h.trans_eq (by ring)

end CutOverlaps.History.Scaled
