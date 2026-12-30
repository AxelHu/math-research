module

public import CommutingLifts.NestedIdealsMixed

/-!
# From the product of alternant ideals to compatibility

This is the forward inclusion of Theorem 2.1 of the paper on generalized
Haiman ideals, after translating the marked point to zero. It covers
both choices of words and all orders of the repeated-word difference.
The reverse inclusion needs the triangular construction, including
the counting and leading-coefficient steps.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

variable {σ : Type*} {a h : ℕ}

/-- Compatibility for all words. It is harmless to test arbitrary
subsets of slots: an unmarked letter makes the difference zero. -/
def RepeatedCompatible (a h : ℕ) (v : (σ → ι) → XYRing ι R) : Prop :=
  (∀ w i, v w ∈ marked i R ^ a) ∧
  ∀ i j, i ≠ j → ∀ w S, mixed i j w S v ∈ pairIdeal i j R ^ (h + S.card)

/-- Transpose the two labels throughout a word with distinct letters. -/
def flip (i j : ι) (w : σ ↪ ι) : σ ↪ ι := w.trans (Equiv.swap i j).toEmbedding

/-- Compatibility for injective words, including the order-zero test. -/
def InjectiveCompatible (a h : ℕ) (v : (σ ↪ ι) → XYRing ι R) : Prop :=
  (∀ w i, v w ∈ marked i R ^ a) ∧
  ∀ i j, i ≠ j → ∀ w, v w ∈ pairIdeal i j R ^ h ∧
    v w - v (flip i j w) ∈ pairIdeal i j R ^ (h+1)

variable [Fintype ι]

theorem compatible_repeated (ha : a ≤ h) {v : (σ → ι) → XYRing ι R}
    (hv : InProduct id a h v) : RepeatedCompatible a h v := by
  refine ⟨hv.origin,?_⟩
  intro i j hij w S
  obtain ⟨P,hp,he⟩ := hv
  have ht : (fun t => specialize t P) = v := funext he
  rw [← ht]
  exact mixed_order i j w S (Ideal.map_mono (product_pair a h ha hij) hp)

theorem compatible_injective (ha : a ≤ h) {v : (σ ↪ ι) → XYRing ι R}
    (hv : InProduct (fun w : σ ↪ ι => (w : σ → ι)) a h v) :
    InjectiveCompatible a h v := by
  refine ⟨hv.origin,?_⟩
  intro i j hij w
  obtain ⟨P,hp,he⟩ := hv
  have hm : P ∈ Ideal.map C (pairIdeal i j R ^ h) :=
    Ideal.map_mono (product_pair a h ha hij) hp
  rw [← he w,← he (flip i j w)]
  exact ⟨specialize_mem hm w, whole_switch i j w hm⟩

end
end CommutingLifts.NestedIdeals
