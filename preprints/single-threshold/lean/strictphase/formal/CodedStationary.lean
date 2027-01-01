import IndependentLetter

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory
open scoped ENNReal
namespace Address

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace E] (p : Measure I) [IsProbabilityMeasure p]

theorem sum_weights : ∑ i, p.real {i} = 1 := by
  have hu : (∑ i, p {i}) = 1 := by
    simp
  unfold Measure.real
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top p _), hu, ENNReal.toReal_one]

/-- Stationarity of the law of the coded series, derived on the actual
    infinite product, with the first letter integrated out. -/
theorem invariant (π : (ℕ → I) → E) (f : I → E → E)
    (hπ : Measurable π) (hf : ∀ i, Measurable (f i))
    (rule : ∀ i ω, π (prepend i ω) = f i (π ω)) (L : Set E) (hL : MeasurableSet L) :
    ((iid p).map π).real L =
      ∑ i, p.real {i} * ((iid p).map π).real (f i ⁻¹' L) := by
  let A := π ⁻¹' L
  let b : I × (ℕ → I) → (ℕ → I) := fun a => prepend a.1 a.2
  have hA : MeasurableSet A := hπ hL
  have eq : iid p A = ∑ i, iid p (π ⁻¹' (f i ⁻¹' L)) * p {i} := by
    calc
      _ = ((p.prod (iid p)).map b) A := congrArg (fun μ : Measure (ℕ → I) => μ A)
        (iid_prepend p).symm
      _ = _ := by
        rw [Measure.map_apply measurable_prepend hA, Measure.prod_apply
          (measurable_prepend hA), lintegral_fintype]
        apply sum_congr rfl
        intro i _
        have h : Prod.mk i ⁻¹' (b ⁻¹' A) = π ⁻¹' (f i ⁻¹' L) := by
          ext ω
          simp only [A, b, Set.mem_preimage, rule]
        rw [h]
  rw [Measure.real, Measure.map_apply hπ hL]
  change (iid p A).toReal = _
  rw [eq, ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  apply sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul, Measure.real, Measure.real, Measure.map_apply hπ (hf i hL), mul_comm]

end Address
end FlagRecovery.Barrier
