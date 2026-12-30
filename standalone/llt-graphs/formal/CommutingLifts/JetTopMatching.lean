module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

/-!
# The prefix rule for matchings on one run
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Match
open Equiv
variable {ι : Type*} [Fintype ι]

/-- Index sources and targets separately by the same finite type.
The two functions give their rows in the run. -/
def Fits (x y : ι → ℕ) (σ : Perm ι) : Prop :=
  ∀ i, x i < y (σ i)

def Prefix (x y : ι → ℕ) : Prop :=
  ∀ t, (univ.filter fun i => y i ≤ t).card ≤ (univ.filter fun i => x i < t).card

theorem prefix_iff (x y : ι → ℕ) : Prefix x y ↔ ∃ σ, Fits x y σ := by
  constructor
  · intro h
    let s (i : ι) := univ.filter (fun a => x a < y i)
    have hall : ∀ u : Finset ι, u.card ≤ (u.biUnion s).card := by
      intro u
      rcases u.eq_empty_or_nonempty with hu | hu
      · simp [hu]
      obtain ⟨b, hb, high⟩ := u.exists_max_image y hu
      refine le_trans ?_ (le_trans (h (y b)) ?_)
      · apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ i, high i hi⟩
      · apply card_le_card
        intro i hi
        exact mem_biUnion.mpr ⟨b, hb, hi⟩
    obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' s).mp hall
    let τ : Perm ι := Equiv.ofBijective f
      ⟨inj, Finite.injective_iff_surjective.mp inj⟩
    refine ⟨τ.symm, ?_⟩
    intro i
    have lt : x (τ (τ.symm i)) < y (τ.symm i) := (mem_filter.mp (mem (τ.symm i))).2
    rwa [apply_symm_apply] at lt
  · rintro ⟨σ, h⟩ t
    apply card_le_card_of_injOn σ.symm _ (σ.symm.injective.injOn)
    intro j hj
    have e := h (σ.symm j)
    rw [apply_symm_apply] at e
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le e (mem_filter.mp hj).2⟩

/-- For actual positive and negative steps the supports in rows are disjoint,
so strictness at the right endpoint costs nothing. -/
theorem prefix_of_disjoint (x y : ι → ℕ)
    (hd : ∀ i j, x i ≠ y j)
    (walk : ∀ t, (univ.filter fun i => y i ≤ t).card ≤
                     (univ.filter fun i => x i ≤ t).card) :
    Prefix x y := by
  intro t
  by_cases h : ∃ j, y j = t
  · obtain ⟨j, rfl⟩ := h
    refine le_trans (walk (y j)) (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (mem_filter.mp hi).2 (hd i j)⟩
  · by_cases ht : t = 0
    · have van : (univ.filter fun i => y i ≤ t) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have := (mem_filter.mp hi).2
        exact h ⟨i, by omega⟩
      simp [van]
    refine le_trans ?_ (le_trans (walk (t-1)) ?_)
    · apply card_le_card
      intro i hi
      have hle := (mem_filter.mp hi).2
      have hne : y i ≠ t := fun e => h ⟨i, e⟩
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · apply card_le_card
      intro i hi
      have := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
end Match

end JetTop

end
end CommutingLifts
