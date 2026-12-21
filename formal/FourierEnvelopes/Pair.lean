import FourierEnvelopes.Factorization

/-!
# The two-position contractions
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable {k : A → ℤ}

omit [Fintype A] [Fintype J] in
theorem minimal_pair (hn : ∀ a, k a ≠ 0) {i j : J} (h : i ≠ j) (x : J → A) :
    MinimalZero (k ∘ x) {i, j} ↔ k (x i) + k (x j) = 0 := by
  constructor
  · intro he
    simpa [h] using he.2.1
  · intro hs
    refine ⟨⟨i, mem_insert_self _ _⟩, by simpa [h] using hs, ?_⟩
    intro t ht hne hz
    have hc : #t < 2 := by
      simpa [h] using card_lt_card ht
    have hp : 0 < #t := card_pos.mpr hne
    obtain ⟨l, rfl⟩ := card_eq_one.mp (show #t = 1 by omega)
    exact hn (x l) (by simpa using hz)

theorem active_pair (d : A) (hn : ∀ a, k a ≠ 0) (v : J → A → ℂ)
    {i j : J} (h : i ≠ j) :
    activeSum d k v {{i, j}} =
      ∑ a, ∑ b, if k a + k b = 0 then v i a * v j b else 0 := by
  let f (p : A × A) := if k p.1 + k p.2 = 0 then v i p.1 * v j p.2 else 0
  have hs : touched ({{i,j}} : Finset (Finset J)) = {i,j} := by ext; simp
  rw [← sum_product univ univ f, activeSum, hs]
  refine sum_bij (fun x _ => (x i, x j)) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩
  · intro x hx y hy he
    apply pinned_ext d _ hx hy
    intro l hl
    rcases mem_insert.mp hl with rfl | hj
    · exact congrArg Prod.fst he
    · rw [mem_singleton.mp hj]
      exact congrArg Prod.snd he
  · rintro ⟨a,b⟩ _
    let z (l : J) := if l = i then a else b
    refine ⟨mask d {i,j} z, mask_mem _ _ _, Prod.ext ?_ ?_⟩
    · exact (mask_eq d _ z _ (mem_insert_self _ _)).trans (if_pos rfl)
    · exact (mask_eq d _ z _ (mem_insert_of_mem (mem_singleton_self _))).trans (if_neg h.symm)
  · intro x _
    simp only [restricted, hs, Satisfies, mem_singleton, forall_eq, minimal_pair hn h,
      prod_insert (show i ∉ ({j} : Finset J) from by simpa using h), prod_singleton, f]

end
end FourierEnvelopes
