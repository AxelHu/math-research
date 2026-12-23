import CutOverlaps.PacketGainRowBudget
import CutOverlaps.PacketGainRowScales
import DistinctPressure.RowTest

/-! The measured quantity in a guarded test is the conditional
information of the ordinary, unshifted grid given the template.
Comparison with the shifted curve costs an absolute constant. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source

def rowInfo (k l : ℕ) (F : Cells (Path q.A)) (v : ℝ) :=
  cmi q.paths (words q.A k) ((q.later k l).pair (q.atScale v)) F

theorem observed_bound {k l r : ℕ} {F : Cells (Path q.A)} {x ζ : ℝ}
    (known : (words q.A k).refines F)
    (uniform : q.Uniform F k (k * Components.tolerance (Scale.resolution x)))
    (inv : q.Inverse r) (large : 2 ≤ x) (small : ζ < 1/20) (margin : 4 ≤ ζ*x)
    (count : k+l ≤ depth ((1-ζ)*x)) (cost : r*(k+l) ≤ depth ((1-ζ)*x)) :
    q.rowInfo k l F ((2+5*ζ)*x) ≤
      (k+l:ℕ) * Scale.span q.track ζ x + 4 * three := by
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
  have inner := q.shifted_test known uniform inv av vv order count visible
    (pay_inverse av gap cost) (pay_forward vv high) (pay_coarse (av.trans aw) low size)
  refine (q.to_ordinary F (q.later k l) (words q.A k) v).trans ((add_le_add inner le_rfl).trans_eq ?_)
  change _ + 3 * three + three = (k+l:ℕ) * (q.track b - q.track a) + 4 * three
  ring

end Source
end DistinctPressure.PacketGain
