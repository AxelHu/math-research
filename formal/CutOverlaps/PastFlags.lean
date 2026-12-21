import CutOverlaps.PastSimplex

/-! Mark an observation by a test known at the past for that symbol.
The amount of posterior mass marked by the test integrates to the
actual probability of seeing a marked symbol. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Cells Ω)

variable (T : Set Ω → Set Ω)

def caught := {x | x ∈ T (C.atPoint x)}

@[simp] theorem caught_inter {U : Set Ω} (hU : U ∈ C.parts) :
    caught C T ∩ U = T U ∩ U := by
  ext x
  by_cases m : x ∈ U <;> simp [caught,m]
  rw [C.eq_of_mem hU m]

theorem caught_meas (mt : ∀ U, MeasurableSet (T U)) :
    MeasurableSet (caught C T) := by
  rw [← C.cover (caught C T)]
  apply MeasurableSet.biUnion C.parts.countable_toSet
  intro U hU
  rw [caught_inter C T hU]
  exact (mt U).inter (C.part_meas hU)

def share (x : Ω) := ∑ U ∈ C.parts, (T U).indicator (posterior G μ U) x

variable {G} (sub : G ≤ M) (known : ∀ U, MeasurableSet[G] (T U))
include sub known

omit [IsProbabilityMeasure μ] in
theorem share_integrable : Integrable (share G μ C T) μ :=
  integrable_finset_sum _ fun U _ => integrable_condExp.indicator (sub _ (known U))

theorem share_mean : (∫ x, share G μ C T x ∂μ) = μ.real (caught C T) := by
  unfold share
  rw [integral_finset_sum _ (fun U _ =>
      (show Integrable (posterior G μ U) μ from integrable_condExp).indicator (sub _ (known U))),
    ←C.mass_sum μ (caught_meas C T (fun U => sub _ (known U)))]
  refine sum_congr rfl fun U hU => ?_
  rw [integral_indicator (sub _ (known U)),posterior,
    setIntegral_condExp sub ((integrable_const (1:ℝ)).indicator (C.part_meas hU)) (known U),
    setIntegral_indicator (C.part_meas hU),setIntegral_const,smul_eq_mul,mul_one,
    caught_inter C T hU]

omit known in
theorem share_nonneg : ∀ᵐ x ∂μ, 0 ≤ share G μ C T x := by
  filter_upwards [regular_ae μ C sub] with x hx
  refine sum_nonneg fun U hU => ?_
  by_cases h : x ∈ T U
  · rw [Set.indicator_of_mem h]
    exact (hx.1 U hU).1
  rw [Set.indicator_of_notMem h]

end CutOverlaps.Dictionary.Past
