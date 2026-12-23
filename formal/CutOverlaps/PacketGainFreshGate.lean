import CutOverlaps.PacketGainFreshWord

/-! A common choice of levels for actual analytic gates.
Rounding the loss up costs at most a factor of two. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe CutOverlaps.History.Tail

namespace Piece
variable (D : Distortion.Data G.map Line.segment)

theorem word_level (u : Piece G) {C : ℝ} (big : 2 ≤ C) (large : D.maximum ≤ C)
    {y : ℝ} (hy : y ∈ Line.segment) :
    comparable C ‖deriv u.wordFun y‖ (period ⌈u.cost⌉₊) := by
  have d := u.word_derivative D ⟨y,hy⟩
  rw [← tol_cost] at d
  have hi := tolerance_anti (Nat.le_ceil u.cost)
  have lo := tolerance_anti (Nat.ceil_lt_add_one (cost_nn u)).le
  have eq : tolerance (u.cost+1) = tolerance u.cost / 2 := by
    rw [tolerance,tolerance,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_neg_one,div_eq_mul_inv]
  rw [eq] at lo
  unfold comparable period
  exact ⟨d.2.trans ((show tolerance u.cost ≤ 2 * tolerance ↑⌈u.cost⌉₊ by
    linarith only [lo]).trans (mul_le_mul_of_nonneg_right big (tolerance_pos _).le)),
    hi.trans (d.1.trans (mul_le_mul_of_nonneg_right large (norm_nonneg _)))⟩

end Piece
namespace Stage

variable {Γ : Type} [MeasurableSpace Γ] {label : Cells Γ}
    {N V : ℕ} {C : ℝ} (D : Distortion.Data G.map Line.segment)
    (J : Γ → Piece G)

def gate (big : 2 ≤ C) (large : D.maximum ≤ C)
    (short : ∀ g, (J g).cost ≤ V)
    (near : ∀ g h, h ∈ label.atPoint g → ∀ y, dist ((J g).act y) ((J h).act y) ≤ period N) :
    Gate G.map label N V C where
  act g := (J g).wordFun
  spell g := (J g).spells
  level g := ⌈(J g).cost⌉₊
  high g := Nat.ceil_le.mpr (short g)
  scale g _ hy := (J g).word_level D big large hy
  near g h eq y hy := by
    have e := near g h eq ⟨y,hy⟩
    change dist ((J g).wordFun ((⟨y,hy⟩ : unitInterval) : ℝ))
      ((J h).wordFun ((⟨y,hy⟩ : unitInterval) : ℝ)) ≤ _
    rw [Piece.word_eq,Piece.word_eq]
    exact e

end Stage
end DistinctPressure.PacketGain
