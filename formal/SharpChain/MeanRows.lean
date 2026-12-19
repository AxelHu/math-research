import SharpChain.Sample
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

namespace SharpChain

namespace Sample

open MeasureTheory Filter
open scoped Classical

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- A one-variable indicator expressed as a cell, as in the finite computation. -/
theorem bit {p : α → Prop} (hp : MeasurableSet {x | p x}) :
    Integrable (fun x => cell (p x)) μ ∧
    (∫ x, cell (p x) ∂μ) = μ.real {x | p x} := by
  have he : (fun x => cell (p x)) = ({x | p x} : Set α).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : p x <;> simp [cell, h]
  rw [he]
  refine ⟨(integrable_const _).indicator hp, ?_⟩
  rw [integral_indicator hp, setIntegral_const, smul_eq_mul, mul_one]

theorem row_int {s : Set (α × α)} (hs : MeasurableSet s) :
    Integrable (fun x => μ.real (Prod.mk x ⁻¹' s)) μ := by
  have hm := (measurable_measure_prodMk_left (ν := μ) hs).ennreal_toReal
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ μ.real (Prod.mk x ⁻¹' s) from ENNReal.toReal_nonneg)]
  exact (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq probReal_univ

def atom (x : α) : ℝ := μ.real {x}

omit [IsProbabilityMeasure μ] in
theorem atom_nonneg (x : α) : 0 ≤ atom μ x := ENNReal.toReal_nonneg

variable [PartialOrder α]

def crossings (α : Type*) [PartialOrder α] : Set (α × α) :=
  {z | ¬ z.2 ≤ z.1 ∧ ¬ z.1 ≤ z.2}

def degree (x : α) : ℝ := μ.real (Prod.mk x ⁻¹' crossings α)

def orderedEvent (α : Type*) [PartialOrder α] : Set (α × α) := {z | z.1 ≤ z.2}

variable {μ} (ho : MeasurableSet (orderedEvent α))
include ho

theorem diagonal_meas : MeasurableSet (Set.diagonal α) := by
  have h : Set.diagonal α = orderedEvent α ∩ Prod.swap ⁻¹' orderedEvent α := by
    ext x
    exact le_antisymm_iff
  exact h ▸ ho.inter (measurable_swap ho)

theorem crossings_meas : MeasurableSet (crossings α) :=
  (measurable_swap ho).compl.inter ho.compl

theorem singletons : MeasurableSingletonClass α := by
  letI : MeasurableEq α := ⟨diagonal_meas ho⟩
  infer_instance

theorem atom_integrable (μ : Measure α) [IsProbabilityMeasure μ] :
    Integrable (atom μ) μ := by
  have he : atom μ = fun x => μ.real (Prod.mk x ⁻¹' Set.diagonal α) := by
    funext x
    have h : Prod.mk x ⁻¹' Set.diagonal α = {x} := by
      ext y
      exact eq_comm
    rw [h, atom]
  rw [he]
  exact row_int μ (diagonal_meas ho)

theorem atom_sum (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset α) :
    ∑ x ∈ s, atom μ x ^ 2 ≤ ∫ x, atom μ x ∂μ := by
  haveI := singletons ho
  have hi := atom_integrable ho μ
  have h : (∫ x in (s : Set α), atom μ x ∂μ) ≤ ∫ x, atom μ x ∂μ :=
    setIntegral_le_integral hi (Eventually.of_forall (atom_nonneg μ))
  rw [setIntegral_finset s hi.integrableOn] at h
  simpa only [smul_eq_mul, atom, pow_two] using h

theorem coincidence (μ : Measure α) [IsProbabilityMeasure μ] (x : α) :
    Integrable (fun y => cell (x = y)) μ ∧
    (∫ y, cell (x = y) ∂μ) = atom μ x := by
  haveI := singletons ho
  have he : {y | x = y} = ({x} : Set α) := by ext y; exact eq_comm
  simpa only [he, atom] using bit μ (p := fun y => x = y) (by rw [he]; exact measurableSet_singleton x)

theorem cmp_integral (μ : Measure α) [IsProbabilityMeasure μ] (x : α) :
    Integrable (cmp x) μ ∧ (∫ y, cmp x y ∂μ) = degree μ x :=
  bit μ (p := fun y => ¬ y ≤ x ∧ ¬ x ≤ y)
    ((crossings_meas ho).preimage (measurable_const.prodMk measurable_id))

theorem degree_integral (μ : Measure α) [IsProbabilityMeasure μ] :
    Integrable (degree μ) μ ∧ (∫ x, degree μ x ∂μ) = (μ.prod μ).real (crossings α) := by
  refine ⟨row_int μ (crossings_meas ho), ?_⟩
  have hb := bit (μ.prod μ) (p := fun z => ¬ z.2 ≤ z.1 ∧ ¬ z.1 ≤ z.2) (crossings_meas ho)
  refine Eq.trans ?_ hb.2
  rw [integral_prod _ hb.1]
  exact integral_congr_ae (Eventually.of_forall fun x => (cmp_integral ho μ x).2.symm)

end Sample

end SharpChain
