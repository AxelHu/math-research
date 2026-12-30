module
public import PriceSplit.Minor

/-!
# Completing a sparse row family

Match each row to a distinct column, maximizing the number of acceptable
matches. An acceptable column for a failed row must be in use by a successful
match. For independent rows this controls the number of exceptions
by a dimension bound, with no separate cost for zero rows or collisions.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β]

/-- Every feasible column of an unmatched row appears among the successful matches. -/
theorem cover_columns [DecidableEq β] (h : Fintype.card α ≤ Fintype.card β) (P : α → β → Prop) :
    ∃ (f : α ↪ β) (G : Finset α), (∀ j ∈ G, P j (f j)) ∧
      ∀ j k, j ∉ G → P j k → k ∈ G.image f := by
  classical
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le h
  let good (g : α ↪ β) := univ.filter (fun j => P j (g j))
  obtain ⟨f, -, hmax⟩ := (univ : Finset (α ↪ β)).exists_max_image
    (fun g => #(good g)) ⟨a, mem_univ _⟩
  refine ⟨f, good f, fun _ hj => (mem_filter.mp hj).2, ?_⟩
  intro j k hj hjk
  by_contra hk
  let g := f.trans (Equiv.swap (f j) k).toEmbedding
  have hsub : good f ⊆ good g := by
    intro i hi
    have h₁ : f i ≠ f j := fun he => hj (f.injective he ▸ hi)
    have h₂ : f i ≠ k := fun he => hk (mem_image.mpr ⟨i, hi, he⟩)
    have hi' : g i = f i := Equiv.swap_apply_of_ne_of_ne h₁ h₂
    exact mem_filter.mpr ⟨mem_univ _, hi'.symm ▸ (mem_filter.mp hi).2⟩
  have hgj : j ∈ good g := by
    have he : g j = k := Equiv.swap_apply_left _ _
    exact mem_filter.mpr ⟨mem_univ _, he.symm ▸ hjk⟩
  exact (Nat.not_lt.mpr (hmax g (mem_univ _)))
    (card_lt_card (ssubset_iff_of_subset hsub |>.mpr ⟨j, hgj, hj⟩))

/-- One nonzero entry in each row, all on distinct columns. -/
noncomputable def monomial [DecidableEq β] (f : α ↪ β) (c : α → K) : Matrix α β K :=
  Matrix.of fun j => Pi.single (f j) (c j)

omit [Fintype β] in
theorem monomial_independent [DecidableEq β] (f : α ↪ β) (c : α → K)
    (hc : ∀ j, c j ≠ 0) : LinearIndependent K (monomial f c).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have h := congrFun hg (f j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [sum_eq_single j] at h
  · change g j * (Pi.single (f j) (c j) : β → K) (f j) = 0 at h
    rw [Pi.single_eq_same] at h
    exact (mul_eq_zero.mp h).resolve_right (hc j)
  · intro i _ hij
    change g i * (Pi.single (f i) (c i) : β → K) (f j) = 0
    simp [Ne.symm hij]
  · simp

end PhasePrices.Split
