import FourierEnvelopes.Pinned
import SemigroupLimits.MinimalZero

/-!
# Families of minimal zero sums

A realized family contains no singletons. If it is not a partial
pairing, some vertex has two distinct neighbours.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [DecidableEq J]

def touched (E : Finset (Finset J)) : Finset J := E.biUnion id

@[simp]
theorem mem_touched {E : Finset (Finset J)} {i : J} :
    i ∈ touched E ↔ ∃ e ∈ E, i ∈ e := by
  simp [touched]

theorem touched_mono {E F : Finset (Finset J)} (h : E ⊆ F) : touched E ⊆ touched F := by
  intro i hi
  obtain ⟨e, he, hi⟩ := mem_touched.mp hi
  exact mem_touched.mpr ⟨e, h he, hi⟩

@[simp]
theorem touched_insert (E : Finset (Finset J)) (e : Finset J) :
    touched (insert e E) = e ∪ touched E := by
  ext i
  simp

def Pairing (E : Finset (Finset J)) : Prop :=
  (∀ e ∈ E, #e = 2) ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e f

def Touch (E : Finset (Finset J)) (i j : J) : Prop :=
  ∃ e ∈ E, i ∈ e ∧ j ∈ e

def Satisfies (k : A → ℤ) (E : Finset (Finset J)) (x : J → A) : Prop :=
  ∀ e ∈ E, MinimalZero (k ∘ x) e

variable {E : Finset (Finset J)} {k : A → ℤ} {x : J → A}

theorem Satisfies.local_eq (h : Satisfies k E x) {y : J → A}
    (hxy : ∀ i ∈ touched E, x i = y i) : Satisfies k E y := by
  intro e he
  have hs : ∀ u ⊆ e, ∑ i ∈ u, (k ∘ y) i = ∑ i ∈ u, (k ∘ x) i := by
    intro u hu
    exact sum_congr rfl fun i hi =>
      congrArg k (hxy i (mem_touched.mpr ⟨e, he, hu hi⟩)).symm
  obtain ⟨hne, hz, hm⟩ := h e he
  refine ⟨hne, (hs _ (Subset.refl _)).trans hz, ?_⟩
  intro u hu hne
  rw [hs u hu.1]
  exact hm u hu hne

theorem Satisfies.neighbour (h : Satisfies k E x) (hk : ∀ a, k a ≠ 0)
    {e : Finset J} (he : e ∈ E) {i : J} (hi : i ∈ e) :
    ∃ j ∈ e, i ≠ j := by
  by_contra! hn
  have heq : e = {i} := Subset.antisymm
    (fun j hj => mem_singleton.mpr (hn j hj).symm) (singleton_subset_iff.mpr hi)
  have hz := (h e he).2.1
  exact hk (x i) (by simpa [heq] using hz)

theorem Satisfies.fork (h : Satisfies k E x) (hk : ∀ a, k a ≠ 0)
    (hn : ¬Pairing E) :
    ∃ t i j, t ≠ i ∧ t ≠ j ∧ i ≠ j ∧ Touch E t i ∧ Touch E t j := by
  by_contra hbad
  have htwo : ∀ e ∈ E, ∀ t ∈ e, ∀ i ∈ e, t ≠ i → e = {t, i} := by
    intro e he t ht i hi hti
    refine Subset.antisymm ?_ (insert_subset ht (singleton_subset_iff.mpr hi))
    intro j hj
    by_cases h₁ : t = j
    · exact mem_insert.mpr (Or.inl h₁.symm)
    by_cases h₂ : i = j
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h₂.symm))
    exact (hbad ⟨t, i, j, hti, h₁, h₂, ⟨e, he, ht, hi⟩, ⟨e, he, ht, hj⟩⟩).elim
  apply hn
  constructor
  · intro e he
    obtain ⟨t, ht⟩ := (h e he).1
    obtain ⟨i, hi, hti⟩ := h.neighbour hk he ht
    exact card_eq_two.mpr ⟨t, i, hti, htwo e he t ht i hi hti⟩
  · intro e he f hf hef
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨i, hi, hti⟩ := h.neighbour hk he ht
    obtain ⟨j, hj, htj⟩ := h.neighbour hk hf ht'
    by_cases hij : i = j
    · subst j
      exact hef ((htwo e he t ht i hi hti).trans (htwo f hf t ht' i hj htj).symm)
    · exact hbad ⟨t, i, j, hti, htj, hij, ⟨e, he, ht, hi⟩, ⟨f, hf, ht', hj⟩⟩

end
end FourierEnvelopes
