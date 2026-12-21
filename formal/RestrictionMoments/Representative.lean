import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic

/-!
# Keeping an entire permutation class of a heaviest word

Words use signed integer letters. A pairing of a word with the negative
of another word, with no internal pairs possible, identifies the two
words up to order.
-/

namespace RestrictionMoments

noncomputable section
open Finset
open scoped Classical

variable {I W : Type*} [Fintype I] [Fintype W]

def Reduced (a : I → ℤ) :=
  ∀ s : Finset I, s.Nonempty → ∑ i ∈ s, a i ≠ 0

def SameClass (a b : I → ℤ) :=
  ∃ π : Equiv.Perm I, ∀ i, a i = b (π i)

def joinWord (a b : I → ℤ) : I ⊕ I → ℤ :=
  Sum.elim a (fun i => -b i)

/-- A permutation giving opposite letters, a weaker requirement than a matching. -/
def Matched (a b : I → ℤ) :=
  ∃ π : Equiv.Perm (I ⊕ I), ∀ i, joinWord a b i + joinWord a b (π i) = 0

omit [Fintype I] in
theorem Reduced.no_pair {a : I → ℤ} (h : Reduced a) (i j : I) :
    a i + a j ≠ 0 := by
  by_cases he : i = j
  · subst j
    have hz : a i ≠ 0 := by simpa using h {i} (singleton_nonempty _)
    omega
  · simpa [he] using h {i,j} (insert_nonempty _ _)

theorem Matched.same_class {a b : I → ℤ} (h : Matched a b) (ha : Reduced a) :
    SameClass a b := by
  obtain ⟨π, hπ⟩ := h
  have he (i : I) : ∃ j : I, π (.inl i) = .inr j := by
    have h' := hπ (.inl i)
    cases hq : π (.inl i) with
    | inl j =>
      rw [hq] at h'
      exact (ha.no_pair i j h').elim
    | inr j => exact ⟨j, rfl⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    apply Sum.inl.inj (β := I)
    apply π.injective
    rw [hf, hf, hij]
  refine ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, ?_⟩
  intro i
  have ho := hπ (.inl i)
  rw [hf] at ho
  change a i + -b (f i) = 0 at ho
  exact sub_eq_zero.mp ho

def fibre (f : W → ℤ) (k : ℤ) := univ.filter (fun i => f i = k)

theorem best_in_each_fibre (f : W → ℤ) (v : W → ℝ) :
    ∃ b : W → W, (∀ i, f (b i) = f i) ∧ (∀ i, v i ≤ v (b i)) ∧
      ∀ i j, f i = f j → b i = b j := by
  have hmax (k : ↥(univ.image f)) :
      ∃ w ∈ fibre f k, ∀ j ∈ fibre f k, v j ≤ v w := by
    obtain ⟨i, hi, he⟩ := mem_image.mp k.property
    exact exists_max_image _ _ ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
  choose b hb h using hmax
  let tag (i : W) : ↥(univ.image f) :=
    ⟨f i, mem_image_of_mem f (mem_univ _)⟩
  exact ⟨fun i => b (tag i), fun i => (mem_filter.mp (hb (tag i))).2,
    fun i => h (tag i) i (mem_filter.mpr ⟨mem_univ _, rfl⟩),
    fun _ _ hij => congrArg b (Subtype.ext hij)⟩

end
end RestrictionMoments
