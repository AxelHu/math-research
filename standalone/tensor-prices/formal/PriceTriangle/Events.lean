module
public import PriceTriangle.Incidence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Grouping cuts by incidence

The ambient space of cuts can have infinite measure. Each reading is
charged on a finite-measure event. The empty incidence always has rank
zero, so it is harmless even if its fiber has infinite measure.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open MeasureTheory Finset Module

variable {X I : Type*} [Fintype I]

/-- The set of readings charged at a cut. -/
def active (E : I → Set X) (x : X) : Finset I := by
  classical
  exact univ.filter fun i => x ∈ E i

theorem mem_active (E : I → Set X) (x : X) (i : I) :
    i ∈ active E x ↔ x ∈ E i := by
  classical
  simp [active]

/-- A measurable family of events indexed by the readings. -/
structure Events (I X : Type*) [MeasurableSpace X] (μ : Measure X) where
  hit : I → Set X
  measurable : ∀ i, MeasurableSet (hit i)
  finite : ∀ i, μ (hit i) ≠ ⊤

namespace Events
variable [MeasurableSpace X] [DecidableEq I]
variable {μ : Measure X} (E : Events I X μ)

/-- All cuts with a given list of charged readings. -/
def fiber (s : Finset I) : Set X := {x | active E.hit x = s}

theorem fiber_measurable (s : Finset I) : MeasurableSet (E.fiber s) := by
  have eq : E.fiber s = ⋂ i, if i ∈ s then E.hit i else (E.hit i)ᶜ := by
    ext x
    rw [fiber,Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff]
    apply forall_congr'
    intro i
    by_cases h : i ∈ s <;> simp [mem_active,h]
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  split
  · exact E.measurable i
  exact (E.measurable i).compl

omit [DecidableEq I] in
theorem fiber_finite {s : Finset I} (hs : s ≠ ∅) : μ (E.fiber s) ≠ ⊤ := by
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hs
  have h : E.fiber s ⊆ E.hit i := by
    intro x hx
    rw [← mem_active,show active E.hit x = s from hx]
    exact hi
  exact (lt_of_le_of_lt (measure_mono h) (lt_top_iff_ne_top.mpr (E.finite i))).ne

def grouped : Incidence I (Finset I) where
  hits := id
  mass s := μ.real (E.fiber s)
  nonneg _ := measureReal_nonneg

theorem integrate_full (f : Finset I → ℝ) (h₀ : f ∅ = 0) :
    Integrable (fun x => f (active E.hit x)) μ ∧
      (∫ x, f (active E.hit x) ∂μ) = ∑ s, μ.real (E.fiber s) * f s := by
  let F := fun s => (E.fiber s).indicator (fun _ => f s)
  have hf : ∀ s ∈ univ, Integrable (F s) μ := by
    intro s _
    apply (integrable_indicator_iff (E.fiber_measurable s)).mpr
    by_cases hs : s = ∅
    · rw [hs,h₀]
      exact integrable_zero X ℝ _
    exact integrableOn_const (E.fiber_finite hs)
  have he (x : X) : f (active E.hit x) = ∑ s, F s x := by
    classical
    rw [sum_eq_single (active E.hit x)]
    · exact (Set.indicator_of_mem (show x ∈ E.fiber (active E.hit x) from rfl)
        (fun _ => f (active E.hit x))).symm
    · intro s _ hs
      exact Set.indicator_of_notMem (show x ∉ E.fiber s from Ne.symm hs) (fun _ => f s)
    simp
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hf,?_⟩
  rw [integral_finsetSum _ hf]
  refine sum_congr rfl fun s _ => ?_
  exact integral_indicator_const (f s) (E.fiber_measurable s)

theorem integrate (f : Finset I → ℝ) (h₀ : f ∅ = 0) :
    (∫ x, f (active E.hit x) ∂μ) = ∑ s, μ.real (E.fiber s) * f s :=
  (E.integrate_full f h₀).2

omit [DecidableEq I] in
theorem integrable_rank (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : I → V) : Integrable
      (fun x => (Set.finrank K (v '' ↑(active E.hit x)) : ℝ)) μ := by
  classical
  exact (E.integrate_full (fun s => (Set.finrank K (v '' ↑s) : ℝ))
    (by rw [coe_empty,Set.image_empty,Set.finrank_empty,Nat.cast_zero])).1

theorem grouped_load (i : I) : E.grouped.load i = μ.real (E.hit i) := by
  let f := fun s : Finset I => if i ∈ s then (1 : ℝ) else 0
  have h := E.integrate f (by simp [f])
  have h₁ : (fun x => f (active E.hit x)) = (E.hit i).indicator (fun _ => (1 : ℝ)) := by
    classical
    funext x
    simp [f,mem_active,Set.indicator]
  rw [h₁,integral_indicator_const _ (E.measurable i),smul_eq_mul,mul_one] at h
  rw [h,Incidence.load,sum_filter]
  simp [f,grouped]
  rfl

theorem grouped_price (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : I → V) :
    E.grouped.price K v =
      ∫ x, (Set.finrank K (v '' ↑(active E.hit x)) : ℝ) ∂μ := by
  symm
  apply E.integrate (fun s => (Set.finrank K (v '' ↑s) : ℝ))
  rw [coe_empty,Set.image_empty]
  rw [Set.finrank_empty,Nat.cast_zero]

end Events
end PhasePrices.Triangle
