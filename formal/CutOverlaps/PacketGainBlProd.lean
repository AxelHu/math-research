import CutOverlaps.PacketGainBlBall

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure Y}
    {P : Y → unitInterval} {ε p w : ℝ}

variable [Fintype X] [Fintype Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem average {A : Set (X × Y)}
    (h : ∀ x, ν.real {y | (x,y) ∈ A} ≤ p) :
    (μ.prod ν).real A ≤ p := by
  have ma := (Set.toFinite A).measurableSet
  let g := A.indicator (fun _ => (1:ℝ))
  have eq : (μ.prod ν).real A = ∫ z, g z ∂μ.prod ν := by
    unfold g
    rw [integral_indicator ma,setIntegral_const,smul_eq_mul,mul_one]
  rw [eq,integral_prod _ Integrable.of_finite]
  have finish : (∫ _ : X, p ∂μ) = p := by simp
  refine le_trans ?_ finish.le
  apply integral_mono (Integrable.of_finite) (integrable_const p)
  intro x
  let B := {y | (x,y) ∈ A}
  have id : (fun y => g (x,y)) = B.indicator (fun _ => (1:ℝ)) := by
    funext y
    simp [g,B,Set.indicator]
  change (∫ y, g (x,y) ∂ν) ≤ p
  rw [id,integral_indicator (Set.toFinite B).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  exact h x

theorem SmallBall.prod {Q : X × Y → unitInterval}
    (h : ∀ x, SmallBall ν (fun y => Q (x,y)) ε p) :
    SmallBall (μ.prod ν) Q ε p := fun z => average (fun x => h x z)

end DistinctPressure.PacketGain.Localization
