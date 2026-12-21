import SemigroupLimits.MinimalZero
import Mathlib.Data.Fintype.EquivFin

/-!
# Transport of the finite ratio hypothesis

The same dictionary as in SemigroupLimits applies on an arbitrary
finite set of positions after padding the word by zeros.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J I : Type*}

theorem preimage_subset (f : J ↪ I) {e : Finset J} {u : Finset I} (h : u ⊆ e.map f) :
    ∃ v ⊆ e, v.map f = u := by
  rw [map_eq_image] at h
  obtain ⟨v, hv, he⟩ := subset_image_iff.mp h
  exact ⟨v, hv, (map_eq_image _ _).trans he⟩

theorem transfer_minimal {f : J ↪ I} {e : Finset J} {x : J → ℤ} {y : I → ℤ}
    (hy : ∀ i, y (f i) = x i) (hm : MinimalZero x e) :
    MinimalZero y (e.map f) := by
  refine ⟨map_nonempty.mpr hm.1, ?_, ?_⟩
  · rw [sum_map]
    simpa only [hy] using hm.2.1
  · intro t ht hne hz
    obtain ⟨u, _, rfl⟩ := preimage_subset f ht.1
    rw [sum_map] at hz
    exact hm.2.2 _ (map_ssubset_map.mp ht) (map_nonempty.mp hne) (by simpa only [hy] using hz)

variable [Fintype J] {n : ℕ} {S : Set ℤ} {R : Finset ℚ}

theorem ratio {x : J → ℤ} {e : Finset J}
    (hR : Ratios n S R) (h₀ : 0 ∈ S) (hsize : Fintype.card J ≤ n)
    (hx : ∀ i, x i ∈ S) (hm : MinimalZero x e) {i j : J} (hi : i ∈ e)
    (hj : j ∈ e) (hn : x j ≠ 0) : ∃ r ∈ R, (x i : ℚ) = r * x j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin n) by simpa using hsize)
  let y := Function.extend f x (fun _ => 0)
  have he : ∀ l, y (f l) = x l := f.injective.extend_apply _ _
  have hy : ∀ l, y l ∈ S := by
    intro l
    by_cases hp : ∃ i, f i = l
    · obtain ⟨i, rfl⟩ := hp
      rw [he]
      exact hx i
    · simpa only [y, Function.extend_apply' _ _ _ hp] using h₀
  have h' := hR.2 y hy (e.map f) (transfer_minimal he hm)
    (f i) (mem_map.mpr ⟨i, hi, rfl⟩) (f j) (mem_map.mpr ⟨j, hj, rfl⟩)
    (by rw [he]; exact hn)
  simpa only [he] using h'

end
end FourierEnvelopes
