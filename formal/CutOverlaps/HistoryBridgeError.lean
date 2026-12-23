import CutOverlaps.HistoryBridgeSeries

/-! The degree-D polynomial comparison is made only after
propagating the original report to the shortened cylinder. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}

theorem expansion (hd : 0 < D) (sol : Solution F G H r R M D)
    (pr : 0 < r) (pos : 0 < |q|) (hx : |x| ≤ L) (room : |q| * L ≤ r) :
    |normalized H q x - poly (coeff H q D) x| ≤ M * L^(D+1) * |q|^D := by
  have loc := (mul_le_mul_of_nonneg_left hx pos.le).trans room
  have y : q*x ∈ disk r := radius.mpr (by rw [abs_mul]; exact loc)
  have sub : uIcc 0 (q*x) ⊆ disk r := uIcc_subset_Icc (center pr) y
  have est := taylor_error D (sol.hol.mono sub)
    (fun t ht => sol.bd t (sub ht) _ (Nat.succ_pos _) le_rfl)
  have m : 0 ≤ M := (abs_nonneg _).trans (sol.bd _ (center pr) 1 zero_lt_one (Nat.succ_pos _))
  rw [sub_zero,abs_mul,mul_pow] at est
  rw [evaluate hd,normalized,←sub_div,abs_div,div_le_iff₀ pos]
  refine est.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_nonneg pos.le _)) m).trans_eq ?_)
  ring

theorem error (hd : 0 < D) (g : Shape G R K D) (sol : Solution F G H r R M D)
    (pr : 0 < r) (pos : 0 < |q|) (hu : Input u L) (hv : Input v L)
    (room : |q| * L ≤ r) (sub : r ≤ R)
    (err : Tracks F G q u v σ) (nn : 0 ≤ σ) (ht : t ∈ seg) :
    |poly (coeff H q D) (u t) - v t| ≤ M * L^(D+1) * |q|^D + 2*K^2*L*σ := by
  have left := expansion hd sol pr pos (hu _ ht) room
  rw [abs_sub_comm] at left
  have right := (pull g sol hu hv room sub err nn pos ht).trans
    (mul_le_mul_of_nonneg_left hv.span (by positivity))
  exact (abs_sub_le _ (normalized H q (u t)) _).trans ((add_le_add left right).trans_eq (by ring))

end CutOverlaps.History.Scaled
