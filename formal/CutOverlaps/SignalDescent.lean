import CutOverlaps.SignalIteration

/-! A new report on an extended probability space still
depends on the original spelling. It descends through any
measurable section without changing its cost or precision. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Signal
open Cells

variable {Ω Λ M : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {π : Λ → Ω} {σ : Ω → Λ} {X R : Cells Ω} {Y : Cells Λ}
    {μ : Measure Ω} {ν : Measure Λ}

theorem back (m : Measurable π) (n : Measurable σ) (right : ∀ x, π (σ x) = x)
    (h : (X.read m).refines Y) : (Y.read n).read m = Y := by
  have same (z : Λ) : Y.atPoint (σ (π z)) = Y.atPoint z := by
    apply Y.stable
    apply h
    change π (σ (π z)) ∈ X.atPoint (π z)
    rw [right]
    exact X.mem _
  apply Cells.ext
  intro z
  ext w
  change σ (π w) ∈ Y.atPoint (σ (π z)) ↔ w ∈ Y.atPoint z
  rw [same]
  constructor
  · intro hw
    have eq := (same w).symm.trans (Y.stable hw)
    rw [←eq]
    exact Y.mem _
  intro hw
  rw [←Y.stable hw,←same]
  exact Y.mem _

theorem down (m : Measurable π) (n : Measurable σ) (right : ∀ x, π (σ x) = x)
    (X : Cells Ω) : (X.read m).read n = X := by
  apply Cells.ext
  intro z
  ext w
  change π (σ w) ∈ X.atPoint (π (σ z)) ↔ w ∈ X.atPoint z
  rw [right,right]

theorem descend [MetricSpace M] [IsFiniteMeasure ν] (f : MeasurePreserving π ν μ)
    (n : Measurable σ) (right : ∀ x, π (σ x) = x)
    (h : (X.read f.measurable).refines Y) (g : Y.refines (R.read f.measurable))
    {F : Ω → M} {t : ℝ} (precision : Resolves Y (F ∘ π) t) :
    ∃ Z : Cells Ω, X.refines Z ∧ Z.refines R ∧ Resolves Z F t ∧
      entropy μ univ Z R = entropy ν univ Y (R.read f.measurable) := by
  refine ⟨Y.read n,?_,?_,?_,?_⟩
  · have ref := read_refines n h
    rwa [down _ _ right] at ref
  · have ref := read_refines n g
    rwa [down _ _ right] at ref
  · intro x y hy
    simpa only [Function.comp_apply,right] using precision (σ x) (σ y) hy
  · have eq := read_entropy f.measurable ν (Y.read n) R
    rw [f.map_eq,back _ _ right h] at eq
    exact eq.symm

end CutOverlaps.Signal
