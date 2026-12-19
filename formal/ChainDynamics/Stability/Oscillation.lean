import ChainDynamics.Variation
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! The bounded-observable characterization of the event distance,
without any topological assumptions on the sample space. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] (μ ν : ProbabilityMeasure X)

/-- Split two laws into their common part and two equal-mass tails.
This only uses the Hahn decomposition for finite measures. -/
theorem tv_balance :
    ∃ A B : Measure X, IsFiniteMeasure A ∧ IsFiniteMeasure B ∧
      (μ : Measure X) + A = (ν : Measure X) + B ∧
      A.real Set.univ = B.real Set.univ ∧ A.real Set.univ ≤ tv μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ : Measure X) (ν : Measure X)
  let A := (ν : Measure X).restrict s - (μ : Measure X).restrict s
  let B := (μ : Measure X).restrict sᶜ - (ν : Measure X).restrict sᶜ
  have ha : A + (μ : Measure X).restrict s = (ν : Measure X).restrict s :=
    Measure.sub_add_cancel_of_le hs.le_on
  have hb : B + (ν : Measure X).restrict sᶜ = (μ : Measure X).restrict sᶜ :=
    Measure.sub_add_cancel_of_le hs.ge_on_compl
  have he : (μ : Measure X) + A = (ν : Measure X) + B := by
    calc
      _ = A + ((μ : Measure X).restrict s + (μ : Measure X).restrict sᶜ) := by
        rw [Measure.restrict_add_restrict_compl hs.measurableSet, add_comm]
      _ = ((ν : Measure X).restrict s + (ν : Measure X).restrict sᶜ) + B := by
        rw [← add_assoc, ha, ← hb, add_assoc, add_comm B]
      _ = _ := by rw [Measure.restrict_add_restrict_compl hs.measurableSet]
  refine ⟨A, B, inferInstance, inferInstance, he, ?_, ?_⟩
  · have hh := congrArg (fun m : Measure X => m.real Set.univ) he
    dsimp only at hh
    rw [measureReal_add_apply, measureReal_add_apply] at hh
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, add_right_inj] using hh
  · have hh := congrArg (fun m : Measure X => m.real Set.univ) ha
    dsimp only at hh
    rw [measureReal_add_apply] at hh
    have hu (ξ : ProbabilityMeasure X) :
        ((ξ : Measure X).restrict s).real Set.univ = (ξ : Measure X).real s := by
      rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      rfl
    rw [hu, hu] at hh
    have h := (abs_le.mp (event_le_tv μ ν hs.measurableSet)).1
    linarith only [hh, h]

theorem tv_integral {f : X → ℝ} {a b : ℝ} (hf : Measurable f) (ha : ∀ x, a ≤ f x)
    (hb : ∀ x, f x ≤ b) (hab : a ≤ b) :
    |(∫ x, f x ∂(μ : Measure X)) - (∫ x, f x ∂(ν : Measure X))| ≤ tv μ ν * (b - a) := by
  obtain ⟨A, B, hA, hB, he, hm, hle⟩ := tv_balance μ ν
  have hh := congrArg (fun m : Measure X => ∫ x, f x ∂m) he
  dsimp only at hh
  rw [integral_add_measure (bounded_integrable hf ha hb (μ : Measure X))
        (bounded_integrable hf ha hb A),
      integral_add_measure (bounded_integrable hf ha hb (ν : Measure X))
        (bounded_integrable hf ha hb B)] at hh
  obtain ⟨ha₁, ha₂⟩ := bounded_integral hf ha hb A
  obtain ⟨hb₁, hb₂⟩ := bounded_integral hf ha hb B
  rw [← hm] at hb₁ hb₂
  apply le_trans _ (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab))
  rw [abs_le, mul_sub]
  constructor <;> linarith only [hh, ha₁, ha₂, hb₁, hb₂]

end AnalyticSpectrum.Uncross
