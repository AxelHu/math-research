import FourierEnvelopes.Dictionary
import FourierEnvelopes.Interactions
import FourierEnvelopes.Mass

/-!
# Uniform cost of all non-pairing intersections

Partition assignments by all the ratios on their prescribed edges.
Both directions are recorded, so equality of either letter determines
equality of its neighbour even when the edge family has cycles.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J]
variable {k : A → ℤ} {E : Finset (Finset J)} {R : Finset ℚ}
variable {S : Set ℤ} {n : ℕ}

abbrev Table (J : Type*) (R : Finset ℚ) := J × J → ↥R

def Records (k : A → ℤ) (E : Finset (Finset J)) (x : J → A) (r : Table J R) : Prop :=
  ∀ i j, Touch E i j → (k (x i) : ℚ) = (r (i,j) : ℚ) * k (x j)

omit [DecidableEq J] in
theorem record (hR : Ratios n S R) (h₀ : 0 ∈ S) (hsize : Fintype.card J ≤ n)
    (hk : ∀ a, k a ∈ S) (hn : ∀ a, k a ≠ 0) (x : J → A) :
    ∃ r : Table J R, Satisfies k E x → Records k E x r := by
  have he : ∀ p : J × J, ∃ r : ↥R, Satisfies k E x → Touch E p.1 p.2 →
      (k (x p.1) : ℚ) = (r : ℚ) * k (x p.2) := by
    intro p
    by_cases h : Satisfies k E x ∧ Touch E p.1 p.2
    · obtain ⟨hs, e, he, hi, hj⟩ := h
      obtain ⟨r, hr, heq⟩ := ratio hR h₀ hsize (fun i => hk (x i)) (hs e he) hi hj (hn _)
      exact ⟨⟨r, hr⟩, fun _ _ => heq⟩
    · exact ⟨⟨0, hR.1⟩, fun hs ht => (h ⟨hs, ht⟩).elim⟩
  exact ⟨fun p => (he p).choose, fun hs i j => (he (i,j)).choose_spec hs⟩

omit [Fintype J] [DecidableEq J] in
theorem same_letter (hi : Function.Injective k) {r : Table J R} {x y : J → A}
    (hx : Records k E x r) (hy : Records k E y r) {i j : J}
    (h : Touch E i j) (hxy : x j = y j) : x i = y i := by
  apply hi
  apply Int.cast_injective (α := ℚ)
  rw [hx _ _ h, hy _ _ h, hxy]

variable [Fintype A] {v : J → A → ℂ} {δ : ℝ}

theorem fixed_cost (d : A) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) (hδ : 0 ≤ δ) (hm : ∀ i a, ‖v i a‖ ≤ δ)
    (hbad : ¬Pairing E) {X : Finset (J → A)} {r : Table J R}
    (hX : ∀ x ∈ X, x ∈ pinned d (touched E) ∧ Satisfies k E x ∧ Records k E x r) :
    ∑ x ∈ X, ∏ i ∈ touched E, ‖v i (x i)‖ ≤ δ := by
  rcases X.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simpa [he] using hδ
  have hs := (hX a ha).2.1
  have hlink : ∀ i j, Touch E i j → Linked X i j := by
    intro i j ht x hx y hy
    have hxy (i j : J) := same_letter (i := i) (j := j) hi (hX x hx).2.2 (hX y hy).2.2
    obtain ⟨e, he, h₁, h₂⟩ := ht
    exact ⟨hxy j i ⟨e, he, h₂, h₁⟩, hxy i j ⟨e, he, h₁, h₂⟩⟩
  have h : Recovers X (touched E) := by
    intro x hx y hy
    exact pinned_ext d _ (hX x hx).1 (hX y hy).1
  have hN : ∀ i ∈ touched E, ∃ j ∈ touched E, i ≠ j ∧ Linked X i j := by
    intro i hi
    obtain ⟨e, he, hi⟩ := mem_touched.mp hi
    obtain ⟨j, hj, hij⟩ := hs.neighbour hn he hi
    exact ⟨j, mem_touched.mpr ⟨e, he, hj⟩, hij, hlink i j ⟨e, he, hi, hj⟩⟩
  obtain ⟨t, i, j, hti, htj, hij, ha, hb⟩ := hs.fork hn hbad
  have h₁ := hlink _ _ ha
  have h₂ := hlink _ _ hb
  obtain ⟨e, he, ht, hi⟩ := ha
  obtain ⟨f, hf, _, hj⟩ := hb
  exact extra_factor hv hδ hm h hN (mem_touched.mpr ⟨e, he, ht⟩)
    (mem_touched.mpr ⟨e, he, hi⟩) (mem_touched.mpr ⟨f, hf, hj⟩) hti htj hij h₁ h₂

theorem total_cost (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S) (hn : ∀ a, k a ≠ 0)
    (hi : Function.Injective k) (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) (hδ : 0 ≤ δ)
    (hm : ∀ i a, ‖v i a‖ ≤ δ) (hbad : ¬Pairing E) :
    (∑ x ∈ pinned d (touched E) with Satisfies k E x,
      ∏ i ∈ touched E, ‖v i (x i)‖) ≤ Fintype.card (Table J R) * δ := by
  let g (x : J → A) := (record (E := E) hR h₀ hsize hk hn x).choose
  rw [← sum_fiberwise _ g]
  calc
    _ ≤ ∑ _r : Table J R, δ := by
      refine sum_le_sum fun r _ => fixed_cost d hn hi hv hδ hm hbad (r := r) ?_
      intro x hx
      obtain ⟨hx, hxr⟩ := mem_filter.mp hx
      obtain ⟨hp, hs⟩ := mem_filter.mp hx
      refine ⟨hp, hs, ?_⟩
      rw [← hxr]
      exact (record hR h₀ hsize hk hn x).choose_spec hs
    _ = _ := by simp

end
end FourierEnvelopes
