import CutOverlaps.PastSelection

/-! Posterior bad mass can be restricted to any event of the
complete history, prior to choosing which direction to test. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Cells Ω)

variable (T : Set Ω → Set Ω)
omit [IsProbabilityMeasure μ] in
theorem share_known (ht : ∀ U, MeasurableSet[G] (T U)) :
    Measurable[G] (share G μ C T) :=
  Finset.measurable_fun_sum _ fun U _ => (posterior_known G μ U).indicator (ht U)

variable {G} (sub : G ≤ M) (known : ∀ U, MeasurableSet[G] (T U))
include sub known

theorem share_restricted {S : Set Ω} (ms : MeasurableSet[G] S) :
    (∫ x in S, share G μ C T x ∂μ) = μ.real (S ∩ caught C T) := by
  unfold share
  rw [integral_finset_sum _ (fun U _ =>
      ((show Integrable (posterior G μ U) μ from integrable_condExp).indicator
        (sub _ (known U))).integrableOn),
    ←C.mass_sum μ ((sub _ ms).inter (caught_meas C T (fun U => sub _ (known U))))]
  refine sum_congr rfl fun U hU => ?_
  rw [setIntegral_indicator (sub _ (known U)),posterior,
    setIntegral_condExp sub ((integrable_const (1:ℝ)).indicator (C.part_meas hU)) (ms.inter (known U)),
    setIntegral_indicator (C.part_meas hU),setIntegral_const,smul_eq_mul,mul_one,
    Set.inter_assoc,Set.inter_assoc,caught_inter C T hU]

theorem high_share {S : Set Ω} (ms : MeasurableSet[G] S) {t : ℝ}
    (high : S ⊆ {x | t < share G μ C T x}) :
    t * μ.real S ≤ μ.real (S ∩ caught C T) := by
  rw [←share_restricted μ C T sub known ms]
  have h := integral_mono_ae (μ := μ.restrict S) (integrable_const t)
    (share_integrable μ C T sub known).integrableOn
    (show (fun _ => t) ≤ᵐ[μ.restrict S] share G μ C T from
      (ae_restrict_mem (sub _ ms)).mono (fun _ h => (high h).le))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

end CutOverlaps.Dictionary.Past
