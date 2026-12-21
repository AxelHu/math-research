import CutOverlaps.Local

/-!
# A finite observation gives actual probability rows

Conditional expectations are constant on each fibre. On unused fibres
we supply a fixed reference law, so the row conditions are pointwise.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {V : Ω → β}

abbrev cells (V : Ω → β) := MeasurableSpace.comap V ⊤

lemma constant_cell {f : Ω → ℝ} (hf : Measurable[cells V] f) {x y : Ω}
    (h : V x = V y) : f x = f y := by
  obtain ⟨s,_,e⟩ := hf (measurableSet_singleton (f y))
  have yin : y ∈ V ⁻¹' s := by rw [e]; exact rfl
  have xin : x ∈ V ⁻¹' s := by
    change V x ∈ s
    rwa [h]
  rw [e] at xin
  exact xin

variable [Fintype α]

def IsRow (p : α → ℝ) := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

lemma actual_row (hm : m ≤ m₀) (hx : ∀ a, MeasurableSet {x | X x = a}) :
    ∀ᵐ x ∂μ, IsRow (fun a => μ[letter X a | m] x) := by
  classical
  have pos (a : α) : ∀ᵐ x ∂μ, 0 ≤ μ[letter X a | m] x := by
    apply condExp_nonneg
    filter_upwards with x
    by_cases h : X x = a <;> simp [letter,h]
  have ints : ∀ a ∈ univ, Integrable (letter X a) μ :=
    fun a _ => (integrable_const _).indicator (hx a)
  have eq : ∑ a, letter X a = fun _ => 1 := by
    ext x
    simp [letter,Set.indicator_apply]
  have h := condExp_finset_sum ints m
  rw [eq,condExp_const hm] at h
  filter_upwards [ae_all_iff.mpr pos,h] with x nn hx
  refine ⟨nn,?_⟩
  rw [← Finset.sum_apply]
  exact hx.symm

lemma rows_of_observation (hm : cells V ≤ m₀) (hx : ∀ a, MeasurableSet {x | X x = a})
    {q : α → ℝ} (hq : IsRow q) :
    ∃ L : β → α → ℝ, (∀ v, IsRow (L v)) ∧
      ∀ᵐ x ∂μ, ∀ a, L (V x) a = μ[letter X a | cells V] x := by
  classical
  let p := fun x a => μ[letter X a | cells V] x
  have choice (v : β) : ∃ l : α → ℝ, IsRow l ∧
      ∀ x, V x = v → IsRow (p x) → ∀ a, l a = p x a := by
    by_cases exists_x : ∃ y, V y = v ∧ IsRow (p y)
    · obtain ⟨y,eq,ok⟩ := exists_x
      refine ⟨p y,ok,?_⟩
      intro x e _ a
      exact constant_cell stronglyMeasurable_condExp.measurable (eq.trans e.symm)
    · exact ⟨q,hq,fun x e hx => (exists_x ⟨x,e,hx⟩).elim⟩
  choose L prob same using choice
  refine ⟨L,prob,?_⟩
  filter_upwards [actual_row (μ := μ) hm hx] with x ok
  exact same _ _ rfl ok

end CutOverlaps
