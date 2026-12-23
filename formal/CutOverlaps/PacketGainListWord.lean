import CutOverlaps.PacketGainListReport
import CutOverlaps.PairProduct
import CutOverlaps.PairGeometry

/-! Control the actual secant of a product by its logarithmic
derivative at the true point, uniformly in the product length.
Working directly with secants also handles orientation reversal. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {P G : ℝ → ℝ}
    (d : Distortion.Data f Line.segment) {y z : ℝ}

def Spells (f : A → ℝ → ℝ) (P : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ w : Word A n, product f w = P

namespace Spells

theorem compose (p : Spells f P) (g : Spells f G) : Spells f (P ∘ G) := by
  obtain ⟨k,u,rfl⟩ := p
  obtain ⟨l,v,rfl⟩ := g
  exact ⟨k+l,Fin.append u v,product_append f u v⟩

include d in
theorem forward (g : Spells f G) (hy : y ∈ Line.segment) : G y ∈ Line.segment := by
  obtain ⟨n,w,rfl⟩ := g
  let u := MobiusOverlaps.Cuts.extend w
  suffices all : ∀ n, composeMaps f n u y ∈ Line.segment from all n
  intro m
  induction m generalizing y with
  | zero => exact hy
  | succ m ih => exact ih (d.forward (u m) hy)

include d in
theorem smooth (g : Spells f G) (hy : y ∈ Line.segment) : DifferentiableAt ℝ G y := by
  obtain ⟨n,w,rfl⟩ := g
  exact d.derivative _ _ hy

include d in
theorem live (g : Spells f G) (hy : y ∈ Line.segment) : 0 < ‖deriv G y‖ := by
  obtain ⟨n,w,rfl⟩ := g
  exact pos_of_mul_pos_right (zero_lt_one.trans_le
    (d.derivative_lower n (MobiusOverlaps.Cuts.extend w) hy))
    (pow_nonneg (zero_le_one.trans d.big) n)

theorem scale (g : Spells f G) (hy : y ∈ Line.segment) (hz : z ∈ Line.segment) :
    dist (G z) (G y) ≤ d.maximum * ‖deriv G y‖ * dist z y ∧
    ‖deriv G y‖ * dist z y ≤ d.maximum * dist (G z) (G y) := by
  obtain ⟨n,w,rfl⟩ := g
  exact d.bilipschitz _ _ hy hz

theorem log_slope (g : Spells f G) (hy : y ∈ Line.segment) (hz : z ∈ Line.segment) :
    |radial (deriv G z) - radial (deriv G y)| ≤ d.rate / Real.log 2 * dist z y := by
  obtain ⟨n,w,rfl⟩ := g
  rw [← Real.dist_eq]
  exact Line.Swap.distortion d w hz hy

theorem log_secant (g : Spells f G) (hy : y ∈ Line.segment) (hz : z ∈ Line.segment)
    (positive : 0 < dist (G z) (G y)) :
    |radial (dist (G z) (G y)) - radial (dist z y) - radial (deriv G y)| ≤
      d.rate / Real.log 2 * dist z y := by
  have b := g.live d hy
  have e : 0 < dist z y := dist_pos.mpr fun hz => (dist_pos.mp positive) (congrArg G hz)
  rw [← Distortion.distance] at positive ⊢
  have a := pos_of_mul_pos_right positive e.le
  obtain ⟨n,w,rfl⟩ := g
  unfold product at a b positive ⊢
  have h := (d.all_words n (MobiusOverlaps.Cuts.extend w) hy hz).1
  have up := Real.log_le_log a h.forward.growth
  have low := Real.log_le_log b h.reverse.growth
  rw [Real.log_mul (Real.exp_pos _).ne' b.ne',Real.log_exp] at up
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne',Real.log_exp] at low
  rw [radial,radial,radial,Real.norm_eq_abs,abs_of_pos positive,
    Real.log_mul e.ne' a.ne',Real.norm_eq_abs (dist z y),abs_of_pos e,← sub_div,← sub_div,
    abs_div,abs_of_pos log_two_pos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [low],by linarith only [up]⟩) log_two_pos.le

end Spells
end DistinctPressure.PacketGain.Probe
