import CutOverlaps.PlaceSelectMeshBudget
import CutOverlaps.PacketGainRowRoom

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open Cells DistinctPressure.PacketGain DistinctPressure

def rowInfo (k l : ℕ) (P : Cells (Path q.R)) (v : ℝ) :=
  cmi q.paths (CutOverlaps.words q.R k) ((q.later k l).pair (q.gate p v)) P

theorem observed {d : ℕ} {P : Cells (Path q.R)} {x ζ : ℝ}
    (known : (CutOverlaps.words q.R k).refines P)
    (uniform : q.Uniform φ I P k (k * Components.tolerance (Scale.resolution x)))
    (inv : q.Inverse φ I d) (large : 2 ≤ x) (small : ζ < 1/20) (margin : 4 ≤ ζ*x)
    (count : k+l ≤ depth ((1-ζ)*x)) (cost : d*(k+l)+1 ≤ depth ((1-ζ)*x)) :
    q.rowInfo p k l P ((2+5*ζ)*x) ≤
      (k+l:ℕ) * Scale.span (q.track p) ζ x + 5 * nine := by
  let a := (1-ζ)*x
  let b := (2+6*ζ)*x
  let w := (1-ζ/2)*x
  let v := (2+5*ζ)*x
  have close := mul_le_mul_of_nonneg_right small.le (by linarith only [large] : 0 ≤ x)
  have av : 2 ≤ a := by unfold a; linarith only [margin,close]
  have vv : 2 ≤ v := by unfold v; linarith only [large,margin]
  have gap : a+2 ≤ w := by unfold a w; linarith only [margin]
  have order : w ≤ v := by unfold w v; linarith only [large,margin]
  have low : w+2 ≤ x := by unfold w; linarith only [margin]
  have high : v+2 ≤ b := by unfold v b; linarith only [margin]
  have aw : a ≤ w := by linarith only [gap]
  have visible := count.trans (depth_mono (aw.trans order))
  have size := (Nat.le_add_right k l).trans (count.trans (depth_mono aw))
  have one : 1 ≤ depth v := le_trans (by decide : 1 ≤ 4) (four_depth vv)
  have fwd := pay_inverse vv high one
  rw [pow_one] at fwd
  exact q.shifted_test p known uniform inv av vv order count visible
    (pay_inverse av gap cost) fwd (pay_coarse (av.trans aw) low size)

theorem row_bound {d : ℕ} {P : Cells (Path q.R)} {x ζ : ℝ}
    (known : (CutOverlaps.words q.R k).refines P)
    (uniform : q.Uniform φ I P k (k * Components.tolerance (Scale.resolution x)))
    (inv : q.Inverse φ I d) (per : (d:ℝ)+1 ≤ x^2) (many : ((k+l:ℕ):ℝ) ≤ x^3)
    (small : ζ < 1/20)
    (fits : 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ)) :
    q.rowInfo p k l P ((2+5*ζ)*x) ≤ (k+l:ℕ) * Scale.span (q.track p) ζ x + 5 * nine := by
  have xbig : 1 ≤ x := by linarith only [fits.1]
  have count := many.trans ((pow_le_pow_right₀ xbig (show 3 ≤ 5 by decide)).trans fits.2.2)
  have cost := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  have power := mul_le_mul_of_nonneg_right per (pow_nonneg (zero_le_one.trans xbig) 3)
  rw [←pow_add] at power
  apply q.observed p known uniform inv fits.1 small fits.2.1 (Nat.cast_le.mp count)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  linarith only [cost,power.trans fits.2.2,one_le_pow₀ xbig (n := 3)]

theorem track_mono : Monotone (q.track p) := (q.mono p).comp depth_mono

theorem track_le (x : ℝ) : q.track p x ≤ q.limit p := q.bounded p _

end Pack

end CutOverlaps.History.Sets
