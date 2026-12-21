import CommonStates.Stability
import CommonStates.Extended

/-!
# Bounds for the number of atoms of the completed intersection

The counting measure is applied to the positive labels, so an infinite
number of common states gives the value infinity.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]


namespace Readout

variable {p : Measure (X × Y)}


variable [IsProbabilityMeasure p]

def stateCount (p : Measure (X × Y)) [IsProbabilityMeasure p] : ℝ≥0∞ :=
  Measure.count (Joint.atoms p (greatest p).left)

theorem state_moment (hp : p ≪ p.fst.prod p.snd) {u : ℝ} (hu : 2 ≤ u) :
    stateCount p ≤
      (∫⁻ x, (p.rnDeriv (p.fst.prod p.snd) x) ^ u ∂p.fst.prod p.snd) ^ (1 / (u - 1)) :=
  (Joint.experiment p (greatest p).mLeft (greatest p).mRight
    (greatest p).agree).count_le_rnDeriv_moment hp hu

theorem state_square (hp : p ≪ p.fst.prod p.snd) :
    stateCount p ≤ ∫⁻ x, (p.rnDeriv (p.fst.prod p.snd) x) ^ 2 ∂p.fst.prod p.snd :=
  (Joint.experiment p (greatest p).mLeft (greatest p).mRight
    (greatest p).agree).count_le_rnDeriv_square hp

theorem state_sup (hp : p ≪ p.fst.prod p.snd) :
    stateCount p ≤ eLpNorm (fun x => (p.rnDeriv (p.fst.prod p.snd) x).toReal)
      ∞ (p.fst.prod p.snd) :=
  ((Joint.experiment p (greatest p).mLeft (greatest p).mRight
    (greatest p).agree).rn hp).count_le_essSup

theorem infinite_tail (hp : p ≪ p.fst.prod p.snd) (hm : stateCount p = ∞)
    {C : ℝ} (hC : C < 1 / 4) :
    ∃ᶠ t in atTop, C < t ^ 2 * (p.fst.prod p.snd).real
      {x | t < (p.rnDeriv (p.fst.prod p.snd) x).toReal} := by
  let a := greatest p
  have hi : (Joint.atoms p a.left).Infinite := by
    intro hf
    unfold stateCount at hm
    rw [Measure.count_apply_finite _ hf] at hm
    exact (ENNReal.natCast_ne_top _) hm
  exact ((Joint.experiment p a.mLeft a.mRight a.agree).rn hp).frequent_large_tail hi hC

end Readout

end CommonStates
