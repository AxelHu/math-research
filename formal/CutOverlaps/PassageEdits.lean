import CommonStates.FiniteEdits

/-! Changes of both half-lines using the entire sample, including arbitrary omitted prefixes. -/

noncomputable section
open MeasureTheory Set Filter CommonStates
open CommonStates.Process
open scoped Classical
namespace CutOverlaps.History.Junction.Editing

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {μ ν : Measure (ℤ → A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : (ℤ → A) → (ℕ → A) × (ℕ → A)}

def dominated (p : Measure ((ℕ → A) × (ℕ → A))) := p ≪ p.fst.prod p.snd

def partialProduct (p : Measure ((ℕ → A) × (ℕ → A))) :=
  ∃ α β : Measure (ℕ → A), IsProbabilityMeasure α ∧ IsProbabilityMeasure β ∧ ¬ p ⟂ₘ α.prod β

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem symmetric {u v : ℕ → A} (h : SameTail u v) : SameTail v u := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨b,a,fun n => (h n).symm⟩

theorem all_edits (h : Ergodic Process.shift μ) (ac : ν ≪ μ) (m : Measurable W)
    (t : ∀ x, SameTail (cut 0 x).1 (W x).1 ∧ SameTail (cut 0 x).2 (W x).2) :
    (dominated (μ.map (cut 0)) ↔ dominated (ν.map W)) ∧
    (dominated (ν.map W) ↔ partialProduct (ν.map W)) := by
  haveI : IsProbabilityMeasure (ν.map W) := Measure.isProbabilityMeasure_map m.aemeasurable
  have left : dominated (μ.map (cut 0)) → dominated (ν.map W) := by
    intro b
    have r := Joint.from_product ((ac.map (m_cut 0)).trans b)
    exact Joint.branches (m_cut 0) m
      (edits m (m_cut 0) (fun x => ⟨symmetric (t x).1,symmetric (t x).2⟩))
      (Measure.AbsolutelyContinuous.refl ν) r
  have middle : dominated (ν.map W) → partialProduct (ν.map W) := by
    exact fun b => ⟨(ν.map W).fst,(ν.map W).snd,inferInstance,inferInstance,
      Joint.not_singular_of_part (Measure.AbsolutelyContinuous.refl _) b (by simp)⟩
  have right : partialProduct (ν.map W) → dominated (μ.map (cut 0)) := by
    rintro ⟨α,β,i,j,k⟩
    exact after_edits h m t ac k
  exact ⟨⟨left,right ∘ middle⟩,⟨middle,left ∘ right⟩⟩

/-- Proposition 2.6.1. Neither the edits nor their lengths need be observed. -/
theorem transfer (h : Ergodic Process.shift μ) (ac : ν ≪ μ) (m : Measurable W)
    (t : ∀ᵐ x ∂ν, SameTail (cut 0 x).1 (W x).1 ∧ SameTail (cut 0 x).2 (W x).2) :
    (dominated (μ.map (cut 0)) ↔ dominated (ν.map W)) ∧
    (dominated (ν.map W) ↔ partialProduct (ν.map W)) := by
  let B := {x | ¬ (SameTail (cut 0 x).1 (W x).1 ∧ SameTail (cut 0 x).2 (W x).2)}
  let N := toMeasurable ν B
  have z : ν N = 0 := (measure_toMeasurable B).trans (ae_iff.mp t)
  let V := N.piecewise (cut 0) W
  have v : Measurable V := Measurable.piecewise (measurableSet_toMeasurable _ _) (m_cut 0) m
  have ok (x) : SameTail (cut 0 x).1 (V x).1 ∧ SameTail (cut 0 x).2 (V x).2 := by
    by_cases u : x ∈ N
    · rw [show V x = cut 0 x by simp [V,u]]
      exact ⟨⟨0,0,fun _ => rfl⟩,⟨0,0,fun _ => rfl⟩⟩
    rw [show V x = W x by simp [V,u]]
    exact not_not.mp (mt (fun hx => subset_toMeasurable ν B hx) u)
  have eq : V =ᵐ[ν] W := by
    have out : ∀ᵐ x ∂ν, x ∉ N := by simpa [ae_iff] using z
    filter_upwards [out] with x hx
    simp [V,hx]
  rw [←Measure.map_congr eq]
  exact all_edits h ac v ok

end CutOverlaps.History.Junction.Editing
end
