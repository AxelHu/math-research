import CutOverlaps.Simultaneous

/-! Simultaneous tests pass to a measure-preserving extension.
The tested set itself need not be measurable. We use its outer
measure and only require measurability of the common good set. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps

variable {Ω Ω' α β : Type*} {f : Ω → Ω'} {T : Ω → Ω} {S : Ω' → Ω'}

theorem window_pull (h : Function.Semiconj f T S) (X : Ω' → α) (n : ℕ) (x : Ω) :
    window T (X ∘ f) n x = window S X n (f x) := by
  funext i
  exact congrArg X (h.iterate_right i.val x)

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure ν] {X : Ω' → α} {V : Ω' → β}
    {G : Set Ω'} {q : α → ℝ} {r c : ℝ}

theorem AllTests.pullback (h : AllTests ν S X V G q r c) (hf : MeasurePreserving f μ ν)
    (hs : Function.Semiconj f T S) :
    AllTests μ T (X ∘ f) (V ∘ f) (f ⁻¹' G) q r c := by
  intro n E marked test many
  apply le_trans _ (h n E marked test many)
  let D := {x | window S X n x ∈ E (window S V n x)} ∩ G
  have eq : {x | window T (X ∘ f) n x ∈ E (window T (V ∘ f) n x)} ∩ f ⁻¹' G =
      f ⁻¹' D := by
    ext x
    simp only [D,mem_inter_iff,mem_setOf_eq,mem_preimage,window_pull hs]
  rw [eq]
  have a := Measure.le_map_apply (μ := μ) hf.measurable.aemeasurable D
  rw [hf.map_eq] at a
  exact ENNReal.toReal_mono (measure_ne_top _ _) a

end CutOverlaps
