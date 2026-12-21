import CutOverlaps.TestUnion

/-! From one test per proposed spelling to a test of one side
of a component cut. Only spellings in that side are proposed. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Decision
open Components

variable {Ω I M : Type*} [MeasurableSpace Ω] [Fintype I]
    [PseudoMetricSpace M] {P O : Cells Ω} {Q : Measure Ω}
    {U : Set Ω} {B : Set I} {code : Ω → I} {x : I → M} {k : ℕ} {β γ : ℝ}

structure Probe (Q : Measure Ω) (P O : Cells Ω) (U : Set Ω) (code : Ω → I) (x : I → M)
    (k : ℕ) (β γ : ℝ) (i : I) where
  E : Set Ω
  measurable : MeasurableSet E
  read : O.refines (Cells.flag E measurable)
  correct : ∀ z ∈ U, code z = i →
    β * Q.real (P.atPoint z) ≤ Q.real (E ∩ P.atPoint z)
  incorrect : ∀ z ∈ U, mesh I k < dist (x i) (x (code z)) →
    dist (x i) (x (code z)) ≤ tolerance k →
    Q.real (E ∩ P.atPoint z) ≤ (γ / Fintype.card I) * Q.real (P.atPoint z)

def AtBand (Q : Measure Ω) (P O : Cells Ω) (U : Set Ω) (code : Ω → I) (x : I → M)
    (k : ℕ) (β γ : ℝ) :=
  ∀ i ∈ code '' U, Nonempty (Probe Q P O U code x k β γ i)

theorem AtBand.mono (h : AtBand Q P O U code x k β γ) {W : Set Ω} (sub : W ⊆ U) :
    AtBand Q P O W code x k β γ := by
  intro i hi
  obtain ⟨t⟩ := h i (image_mono sub hi)
  exact ⟨⟨t.E,t.measurable,t.read,fun z hz => t.correct z (sub hz),
    fun z hz => t.incorrect z (sub hz)⟩⟩

theorem AtBand.choose (h : AtBand Q P O U code x k β γ)
    (nn : 0 ≤ γ) (cover : spans x (code '' U) k)
    (apart : ∀ i ∈ B, ∀ j ∈ Bᶜ, mesh I k < dist (x i) (x j)) (i : I) :
    ∃ E, ∃ mE : MeasurableSet E, O.refines (Cells.flag E mE) ∧
      (∀ z ∈ U, code z ∈ B → code z = i →
        β * Q.real (P.atPoint z) ≤ Q.real (E ∩ P.atPoint z)) ∧
      (∀ z ∈ U, code z ∉ B →
        Q.real (E ∩ P.atPoint z) ≤ (γ / Fintype.card I) * Q.real (P.atPoint z)) := by
  by_cases live : i ∈ (code '' U) ∩ B
  · obtain ⟨t⟩ := h i live.1
    refine ⟨t.E,t.measurable,t.read,fun z hz _ e => t.correct z hz e,?_⟩
    intro z hz out
    exact t.incorrect z hz (apart i live.2 _ out) (cover i live.1 _ (mem_image_of_mem code hz))
  refine ⟨∅,MeasurableSet.empty,(flag_iff _).mpr (by simp),?_,?_⟩
  · intro z hz mem eq
    exact (live (eq ▸ (show code z ∈ (code '' U) ∩ B from
      ⟨mem_image_of_mem _ hz,mem⟩))).elim
  intro z _ _
  rw [empty_inter,measureReal_empty]
  exact mul_nonneg (div_nonneg nn (Nat.cast_nonneg _)) measureReal_nonneg

theorem AtBand.combine [IsFiniteMeasure Q] (h : AtBand Q P O U code x k β γ)
    (nn : 0 ≤ γ) (cover : spans x (code '' U) k)
    (apart : ∀ i ∈ B, ∀ j ∈ Bᶜ, mesh I k < dist (x i) (x j)) :
    ∃ E, ∃ mE : MeasurableSet E, O.refines (Cells.flag E mE) ∧
      (∀ z ∈ U, code z ∈ B → β * Q.real (P.atPoint z) ≤ Q.real (E ∩ P.atPoint z)) ∧
      (∀ z ∈ U, code z ∉ B → Q.real (E ∩ P.atPoint z) ≤ γ * Q.real (P.atPoint z)) := by
  choose E mE read good bad using h.choose nn cover apart
  refine ⟨⋃ i, E i,MeasurableSet.iUnion mE,flag_union mE read,?_,?_⟩
  · intro z hz mem
    exact (good (code z) z hz mem rfl).trans
      (measureReal_mono (inter_subset_inter (subset_iUnion E (code z)) Subset.rfl))
  intro z hz out
  exact union_price nn (fun i => bad i z hz out)

end CutOverlaps.Decision
