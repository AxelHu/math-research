import CutOverlaps.HistoryBridgeSolution

/-! Comparing output secants after shrinking the common inner
interval. This keeps the unknown prefix and its length out of the
auxiliary label. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}

def gap (u : ℝ → ℝ) := u 1 - u 0

def read (F : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ) (x : ℝ) := F (q * u x)

lemma zero : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
lemma one : (1:ℝ) ∈ seg := ⟨zero_le_one,le_rfl⟩

def Input (u : ℝ → ℝ) (L : ℝ) : Prop := ∀ t ∈ seg, |u t| ≤ L

lemma Input.mem (hu : Input u L) (small : |q| * L ≤ R) (hx : t ∈ seg) :
    q * u t ∈ disk R := by
  rw [radius,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hu _ hx) (abs_nonneg _)).trans small

lemma Input.span (hu : Input u L) : |gap u| ≤ 2*L := by
  have e := abs_sub_le (u 1) 0 (u 0)
  rw [sub_zero,zero_sub,abs_neg] at e
  rw [two_mul]
  exact e.trans (add_le_add (hu _ one) (hu _ zero))

theorem Shape.gap_bounds (f : Shape F R K n) (hu : Input u L) (small : |q| * L ≤ R) :
    |gap (read F q u)| ≤ K * size F * (|q| * |gap u|) ∧
      size F * (|q| * |gap u|) ≤ K * |gap (read F q u)| := by
  have e := f.sec (hu.mem small one) (hu.mem small zero)
  rw [←mul_sub,abs_mul] at e
  exact e

def Tracks (F G : ℝ → ℝ) (q : ℝ) (u v : ℝ → ℝ) (σ : ℝ) : Prop :=
  ∀ t ∈ seg, |read F q u t - read G q v t| ≤ σ * |gap (read G q v)|

theorem Tracks.gap_le (err : Tracks F G q u v σ) (small : σ ≤ 1/2) :
    |gap (read F q u)| ≤ 2 * |gap (read G q v)| := by
  let A := read F q u
  let B := read G q v
  have a : |A 1 - B 1| ≤ 1/2 * |gap B| :=
    (err _ one).trans (mul_le_mul_of_nonneg_right small (abs_nonneg _))
  have b : |A 0 - B 0| ≤ 1/2 * |gap B| :=
    (err _ zero).trans (mul_le_mul_of_nonneg_right small (abs_nonneg _))
  rw [abs_sub_comm] at b
  refine (abs_sub_le _ (B 1) _).trans ?_
  refine (add_le_add a ((abs_sub_le _ (B 0) _).trans (add_le_add le_rfl b))).trans_eq ?_
  change 1/2 * |gap B| + (|gap B| + 1/2 * |gap B|) = 2 * |gap B|
  ring

def ratio (K : ℝ) := 4*K^2

theorem scales (f : Shape F R K n) (g : Shape G R K n)
    (pos : 0 < |q|) (hu : Input u L) (hv : Input v L) (room : |q| * L ≤ R)
    (lo : 0 < |gap u|) (rel : |gap v| ≤ 2 * |gap u|)
    (err : Tracks F G q u v σ) (small : σ ≤ 1/2) :
    size F ≤ ratio K * size G := by
  have k := f.kpos.le
  have left := (f.gap_bounds hu room).2
  have right := (g.gap_bounds hv room).1
  have up := right.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rel pos.le)
    (mul_nonneg k g.live.le))
  apply le_of_mul_le_mul_right _ (mul_pos pos lo)
  refine left.trans ((mul_le_mul_of_nonneg_left ((err.gap_le small).trans
    (mul_le_mul_of_nonneg_left up (by norm_num))) k).trans_eq ?_)
  unfold ratio
  ring

end CutOverlaps.History.Scaled
