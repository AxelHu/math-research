import AnalyticSpectrum.Uncross.Pair

/-! Positive finite weights extracted from a measure concentrated on a
finite set, and transport by an arbitrary function on that finite set. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open Finset MeasureTheory
open scoped Classical

variable {X : Type*}

section Push

variable (s : Finset X) (w : X → ℝ) (φ : X → X)

def pushed (y : X) : ℝ := ∑ x ∈ s, if φ x = y then w x else 0

def atoms : Finset X := (s.image φ).filter fun y => 0 < pushed s w φ y

theorem pushed_nonneg (hw : ∀ x ∈ s, 0 ≤ w x) (y : X) : 0 ≤ pushed s w φ y := by
  refine sum_nonneg fun x hx => ?_
  split
  · exact hw _ hx
  · exact le_rfl

theorem atom_mem {y : X} (hy : y ∈ atoms s w φ) : ∃ x ∈ s, φ x = y :=
  mem_image.mp (mem_filter.mp hy).1

theorem atom_pos {y : X} (hy : y ∈ atoms s w φ) : 0 < pushed s w φ y :=
  (mem_filter.mp hy).2

theorem pushed_sum (hw : ∀ x ∈ s, 0 ≤ w x) (f : X → ℝ) :
    ∑ y ∈ atoms s w φ, pushed s w φ y * f y = ∑ x ∈ s, w x * f (φ x) := by
  calc
    _ = ∑ y ∈ s.image φ, pushed s w φ y * f y := by
      apply sum_subset (filter_subset _ _)
      intro y hy hny
      have h : ¬0 < pushed s w φ y := fun h => hny (mem_filter.mpr ⟨hy, h⟩)
      rw [le_antisymm (not_lt.mp h) (pushed_nonneg s w φ hw y), zero_mul]
    _ = _ := by
      simp only [pushed, Finset.sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_ite_eq, if_pos (mem_image_of_mem φ hx)]

theorem pushed_total (hw : ∀ x ∈ s, 0 ≤ w x) (ht : ∑ x ∈ s, w x = 1) :
    ∑ y ∈ atoms s w φ, pushed s w φ y = 1 := by
  simpa only [mul_one, ht] using pushed_sum s w φ hw (fun _ => 1)

end Push

section Finite

variable [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : ProbabilityMeasure X) (s : Finset X)

theorem integral_atoms (hs : (s : Set X) ∈ ae (μ : Measure X)) {f : X → ℝ} (hf : Test f) :
    (∫ x, f x ∂(μ : Measure X)) = ∑ x ∈ s, (μ : Measure X).real {x} * f x := by
  have h := setIntegral_finset (μ := (μ : Measure X)) s (hf (μ : Measure X)).integrableOn
  have hrest : (μ : Measure X).restrict (s : Set X) = (μ : Measure X) :=
    Measure.restrict_eq_self_of_ae_mem hs
  rw [hrest] at h
  simpa only [smul_eq_mul] using h

theorem total_atoms (hs : (s : Set X) ∈ ae (μ : Measure X)) :
    ∑ x ∈ s, (μ : Measure X).real {x} = 1 := by
  have h := integral_atoms μ s hs (f := fun _ => 1) (fun _ _ => integrable_const _)
  simpa using h.symm

end Finite

end AnalyticSpectrum.Uncross
