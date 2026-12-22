import CutOverlaps.GroupGainCoupled

/-! Entropy triangle inequality. Add the same independent noise to
both variables. Their difference is unchanged, and given both original
draws the observations recover the noise value. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open Dictionary Cells

variable {X Y B : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  (Q : Measure B) [IsProbabilityMeasure Q]
  (u : X → ℤ) (v : Y → ℤ)

theorem triangle (w : B → ℤ) :
    cost (μ.prod ν) (gap u v) + cost Q w ≤ joined μ Q u w + joined ν Q v w := by
  let P := (μ.prod ν).prod Q
  let D := label (fun z : (X × Y) × B => gap u v z.1)
  let J := label (coupled u v w w)
  let R := label (Prod.fst : (X × Y) × B → X × Y)
  have joint : J.refines D := by
    intro z r hr
    have e : coupled u v w w r = coupled u v w w z := hr
    simp only [coupled,Prod.mk.injEq] at e
    change gap u v r.1 = gap u v z.1
    unfold gap
    linarith only [e.1,e.2]
  have known : R.refines D := fun z r hr => congrArg (gap u v) (show r.1 = z.1 from hr)
  have split := Shared.chain P D J (blank _)
  rw [Cells.pair_comm D J,absorbed joint,pair_unit] at split
  have given : entropy P univ J R = cost Q w := by
    apply given_left
    intros
    simp [coupled]
  have diff : entropy P univ D (blank _) = cost (μ.prod ν) (gap u v) :=
    Packet.fst_price (μ.prod ν) Q (gap u v)
  rw [←diff,←given]
  refine le_trans (add_le_add le_rfl (entropy_mono P MeasurableSet.univ J known)) ?_
  rw [←split]
  exact paired_bound μ ν Q u v w w

end CutOverlaps.GroupGain
