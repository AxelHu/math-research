import FourierEnvelopes.Dictionary
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators


/-!
# Uniform multiplicity of reduced representations

Compare two words of equal sum. A minimal zero relation through a
position in the first word must reach the second word. Recording one
ratio and one target per position is sufficient.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] {n : ℕ} {S : Set ℤ} {R : Finset ℚ}

theorem crossing_ratio (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : 2 * Fintype.card J ≤ n) {x y : J → ℤ}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, -y i ∈ S)
    (hn : ∀ i, x i ≠ 0) (hr : Reduced x)
    (hsum : ∑ i, x i = ∑ i, y i) (i : J) :
    ∃ p : J × ↥R, (x i : ℚ) = (p.2 : ℚ) * (-y p.1 : ℤ) := by
  let z : J ⊕ J → ℤ := Sum.elim x (fun j => -y j)
  have hsz : Fintype.card (J ⊕ J) ≤ n := by
    rw [Fintype.card_sum, ← two_mul]
    exact hsize
  have hz : ∀ p, z p ∈ S := by
    rintro (j | j)
    · exact hx j
    · exact hy j
  have htotal : ∑ p, z p = 0 := by
    rw [Fintype.sum_sum_type]
    simp [z, sum_neg_distrib, hsum]
  obtain ⟨e, hi, hm⟩ := minimal_through z htotal (Sum.inl i)
  have he : ∃ j, Sum.inr j ∈ e := by
    by_contra! habs
    let f : J ↪ J ⊕ J := Function.Embedding.inl
    have he : e ⊆ univ.map f := by
      rintro (j | j) hj
      · exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
      · exact (habs j hj).elim
    obtain ⟨t, _, rfl⟩ := preimage_subset _ he
    have hi' : i ∈ t := by
      obtain ⟨j, hj, hj'⟩ := mem_map.mp hi
      exact (show j = i from f.injective hj') ▸ hj
    have hz' := hm.2.1
    rw [sum_map] at hz'
    exact hn i (hr t hz' i hi')
  obtain ⟨j, hj⟩ := he
  obtain ⟨r, hr, heq⟩ := ratio hR h₀ hsz hz hm hi hj (hm.no_zero hi (hn i) hj)
  exact ⟨(j, ⟨r, hr⟩), heq⟩

def multiplicity (J : Type*) [Fintype J] (R : Finset ℚ) : ℕ :=
  (Fintype.card J * R.card)^Fintype.card J

variable [DecidableEq J] [Fintype A] {k : A → ℤ}

theorem representation_bound (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : 2 * Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S)
    (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (l : ℤ) :
    #{x : J → A | Reduced (k ∘ x) ∧ ∑ i, k (x i) = l} ≤ multiplicity J R := by
  let X := univ.filter (fun x : J → A => Reduced (k ∘ x) ∧ ∑ i, k (x i) = l)
  change X.card ≤ _
  rcases X.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · simp [he]
  have hys := (mem_filter.mp hy).2.2
  have h (x : ↥X) (i : J) : ∃ p : J × ↥R, (k (x.val i) : ℚ) =
      (p.2 : ℚ) * (-k (y p.1) : ℤ) := by
    obtain ⟨hr, hxs⟩ := (mem_filter.mp x.property).2
    exact crossing_ratio (x := k ∘ x.val) (y := k ∘ y) hR h₀ hsize
      (fun _ => hk _) (fun _ => hk' _) (fun _ => hn _) hr (hxs.trans hys.symm) i
  let code (x : ↥X) (i : J) := (h x i).choose
  have hc : Function.Injective code := by
    intro x z hxz
    apply Subtype.ext
    funext i
    apply hi
    apply Int.cast_injective (α := ℚ)
    have hs : (h x i).choose = (h z i).choose := congrFun hxz i
    rw [(h x i).choose_spec, hs]
    exact (h z i).choose_spec.symm
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, multiplicity]
    using Fintype.card_le_of_injective code hc

end
end FourierEnvelopes
