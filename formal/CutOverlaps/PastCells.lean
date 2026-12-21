import CutOverlaps.PastEntropy

/-! Restrict the infinite-past entropy bound to each finite cell
before the direction is chosen. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]


def entropyAt (C : Cells Ω) (x : Ω) := ∑ U ∈ C.parts, term G μ U x

variable {G} (sub : G ≤ M) (C : Cells Ω)
include sub

theorem entropy_integrable : Integrable (entropyAt G μ C) μ :=
  integrable_finset_sum _ fun _ h => term_integrable μ sub (C.part_meas h)

theorem entropy_on {U : Set Ω} (known : MeasurableSet[G] U) :
    (∫ x in U, entropyAt G μ C x ∂μ) ≤ entropy μ U C (blank _) := by
  unfold entropyAt
  rw [integral_finset_sum _ (fun _ h =>
    (term_integrable μ sub (C.part_meas h)).integrableOn),entropy,
    score_row μ C (blank _) (sub U known) U Set.univ (fun x _ => blank_at x)]
  simp only [Set.inter_univ]
  exact sum_le_sum fun _ h => term_bill μ sub (C.part_meas h) known

theorem local_test {U : Set Ω} (known : MeasurableSet[G] U)
    {b r : ℝ} {e : Ω → ℝ} (it : Integrable e μ)
    (test : ∀ᵐ x ∂μ, r ≤ entropyAt G μ C x + b + e x) :
    μ.real U * r ≤ μ.real U * (entropy (ProbabilityTheory.cond μ U) Set.univ C (blank _) + b) +
      (∫ x in U, e x ∂μ) := by
  have h := integral_mono_ae (μ := μ.restrict U) (integrable_const r)
    ((((entropy_integrable μ sub C).integrableOn).add (integrable_const b)).add it.integrableOn)
    (ae_restrict_of_ae test)
  change (∫ _ in U, r ∂μ) ≤ (∫ x in U, entropyAt G μ C x + b + e x ∂μ) at h
  have bound := entropy_on μ sub C known
  rw [normalized_entropy μ (sub U known)] at bound
  have ic := (entropy_integrable μ sub C).integrableOn (s := U)
  have iz : Integrable (fun x => entropyAt G μ C x + b) (μ.restrict U) :=
    ic.add (integrable_const b)
  rw [integral_add iz it.integrableOn,
    integral_add ic (integrable_const b),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul] at h
  linarith only [h,bound]

end CutOverlaps.Dictionary.Past
