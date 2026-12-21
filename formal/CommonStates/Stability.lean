import CommonStates.FiniteEdits
import CommonStates.Separate

/-!
# The two alternatives survive finite edits and a change of weight

The same natural-valued common state represents all events measurable
on both sides before editing. Its existence already follows from one
edited pair having a nonsingular piece.
-/

open MeasureTheory Set Filter

namespace CommonStates.Process

universe u

variable {Λ : Type u} [MeasurableSpace Λ]

omit [MeasurableSpace Λ] in
theorem SameTail.symm {x y : ℕ → Λ} (h : SameTail x y) : SameTail y x := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨b, a, fun n => (h n).symm⟩

variable [MeasurableSingletonClass Λ] [Countable Λ]
variable {μ : Measure (ℤ → Λ)} [IsProbabilityMeasure μ]
variable {W : (ℤ → Λ) → (ℕ → Λ) × (ℕ → Λ)} (hW : Measurable W)
    (he : ∀ x, SameTail (cut 0 x).1 (W x).1 ∧ SameTail (cut 0 x).2 (W x).2)
    {ν : Measure (ℤ → Λ)} [IsFiniteMeasure ν] (hν : ν ≪ μ)

include hW he hν in
theorem edit_domination
    (hp : μ.map (cut 0) ≪ (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd) :
    ν.map W ≪ (ν.map W).fst.prod (ν.map W).snd := by
  let b := edits hW (m_cut 0) (fun x => ⟨(he x).1.symm, (he x).2.symm⟩)
  have h := Joint.branches (m_cut 0) hW b hν ((hν.map (m_cut 0)).trans hp)
  exact Joint.from_product h

include hW he hν in
theorem edit_iff (h : Ergodic shift μ) (hn : ν Set.univ ≠ 0) :
    (μ.map (cut 0) ≪ (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd) ↔
    ¬ ν.map W ⟂ₘ (ν.map W).fst.prod (ν.map W).snd := by
  refine ⟨fun hp => ?_, after_edits h hW he hν⟩
  apply Joint.not_singular_of_part Measure.AbsolutelyContinuous.rfl (edit_domination hW he hν hp)
  rwa [Measure.map_apply hW MeasurableSet.univ, preimage_univ]

include hW he hν in
theorem edited_state (h : Ergodic shift μ)
    {α β : Measure (ℕ → Λ)} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hn : ¬ ν.map W ⟂ₘ α.prod β) :
    let p := μ.map (cut 0)
    ∃ a : Readout p ℕ,
      (∀ U, Readout.CommonEvent p U ↔ ∃ D : Set ℕ, U =ᵐ[p] {x | a.left x.1 ∈ D}) ∧
      ∀ s, p (a.level s) ≠ 0 →
        let r := ProbabilityTheory.cond p (a.level s)
        IsProbabilityMeasure r ∧ r ≪ r.fst.prod r.snd ∧ Readout.Trivial r := by
  let p := μ.map (cut 0)
  letI : IsProbabilityMeasure p := Measure.isProbabilityMeasure_map (m_cut 0).aemeasurable
  have hp : p ≪ p.fst.prod p.snd := after_edits h hW he hν hn
  exact ⟨Readout.greatest p, Readout.commonEvent_iff hp, Readout.fixed_state hp⟩

end CommonStates.Process
