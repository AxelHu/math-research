import CutOverlaps.HistoryCylinderStep

/-! One polynomial-size rounding set, independent of the marker,
the requested accuracy and all length constants. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {m : ℕ} {x y L H γ δ : ℝ} {u v : ℝ → ℝ}

abbrev Bin (m : ℕ) := Fin ((m+1)^2)
abbrev Stamp (m : ℕ) := Bin m × Bool × Bin m

def bucket (m : ℕ) (H γ x : ℝ) : Bin m :=
  ⟨⌊(x+H*m)/γ⌋₊ % ((m+1)^2),Nat.mod_lt _ (by positivity)⟩

theorem bucket_eq (pg : 0 < γ) (p : 2*H ≤ γ*m) (hx : |x| ≤ H*m) :
    (bucket m H γ x).val = ⌊(x+H*m)/γ⌋₊ := by
  apply Nat.mod_eq_of_lt
  have lo := (abs_le.mp hx).1
  have hi := (abs_le.mp hx).2
  have nonneg : 0 ≤ (x+H*m)/γ := div_nonneg (by linarith) pg.le
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine (Nat.floor_le nonneg).trans_lt ?_
  push_cast
  apply (div_lt_iff₀ pg).mpr
  linarith only [hi,pg,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg m),
    mul_nonneg pg.le (Nat.cast_nonneg m)]

theorem bucket_near (pg : 0 < γ) (p : 2*H ≤ γ*m)
    (hx : |x| ≤ H*m) (hy : |y| ≤ H*m)
    (same : bucket m H γ x = bucket m H γ y) : |y-x| ≤ γ := by
  have eq := congrArg Fin.val same
  rw [bucket_eq pg p hx,bucket_eq pg p hy] at eq
  have near {a b : ℝ} (ha : |a| ≤ H*m)
      (e : ⌊(a+H*m)/γ⌋₊ = ⌊(b+H*m)/γ⌋₊) : b-a ≤ γ := by
    have up := Nat.lt_floor_add_one ((b+H*m)/γ)
    rw [←e] at up
    have lo := (abs_le.mp ha).1
    have small := up.trans_le (add_le_add_left
      (Nat.floor_le (show 0 ≤ (a+H*m)/γ from div_nonneg (by linarith) pg.le)) _)
    rw [div_add_one pg.ne',div_lt_div_iff_of_pos_right pg] at small
    linarith
  exact abs_sub_le_iff.mpr ⟨near hx eq,near hy eq.symm⟩

theorem bucket_eventually (pg : 0 < γ) (H : ℝ) :
    ∀ᶠ m : ℕ in atTop, 2 * H ≤ γ * m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*H/γ))] with m le
  rw [mul_comm γ]
  exact (div_le_iff₀ pg).mp le

end CutOverlaps.History.Cylinder
