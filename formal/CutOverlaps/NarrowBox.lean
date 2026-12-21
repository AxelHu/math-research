import CutOverlaps.NarrowFlag

/-! Tests are allowed to depend on earlier answers.
Only two requirements are needed at each parent. The
admissibility condition survives coordinate cuts, and
one cut of the indicated price exists on each interval. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω I : Type*}

def thin (g : Ω → ℝ) (r : ℝ) (C : Set Ω) :=
  ∃ a, ∀ x ∈ C, g x ∈ Icc a (a+r)

def fits (f : I → Ω → ℝ) (r : ℝ) (C : Set Ω) :=
  ∀ i, thin (f i) r C

def Stable (P : Set Ω → Prop) (f : I → Ω → ℝ) :=
  ∀ C, P C → ∀ i t, P (C ∩ {x | f i x ≤ t}) ∧ P (C ∩ {x | f i x ≤ t}ᶜ)

theorem thin.mono {g : Ω → ℝ} {r : ℝ} {C D : Set Ω} (h : thin g r C) (sub : D ⊆ C) :
    thin g r D := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun _ hx => h _ (sub hx)⟩

theorem fits.mono {f : I → Ω → ℝ} {r : ℝ} {C D : Set Ω} (h : fits f r C) (sub : D ⊆ C) :
    fits f r D := fun i => (h i).mono sub

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

def Cuts (μ : Measure Ω) (Y : Cells Ω) (P : Set Ω → Prop) (f : I → Ω → ℝ)
    (r : ℝ) (F : Bill Ω) :=
  ∀ C, P C → fits f r C → ∀ i a, ∃ t ∈ Icc a (a+r/3),
    entropy μ C (test {x | f i x ≤ t}) Y ≤ F C

theorem free (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Cells Ω) (P : Set Ω → Prop)
    (f : I → Ω → ℝ) {r : ℝ} (pos : 0 ≤ r) :
    Cuts μ Y P f r (Bill.mass μ) :=
  fun C _ _ i a => ⟨a,⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩,cheap μ Y C _⟩

end CutOverlaps.Dictionary.Narrow
