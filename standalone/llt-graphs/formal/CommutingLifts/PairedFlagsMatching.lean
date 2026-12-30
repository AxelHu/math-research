module
public import CommutingLifts.PairedFlagsReduction
public import CommutingLifts.PairedFlagsReroute

/-!
# Specialization to every allowed matching and survival of endpoint factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open Finset
open scoped Classical

namespace Newton

open PowerSeries

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

/-- Pair the b-th right label with the σ(b)-th left label.
For the vanishing argument shared labels need not be fixed. -/
theorem on_matching (u : ℕ → R) (A L : ι → ℕ) (σ : Equiv.Perm ι)
    (hσ : ∀ j, A (σ j) ≤ L j) (hu : ∀ j, u (A (σ j)) = u (L j))
    (b m : ℕ) (hm : (below A b).card - (below L b).card < m) :
    relation u A L b m = 0 := by
  have h : (below L b).image σ ⊆ below A b := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simp [below] at hj ⊢
    exact le_trans (hσ j) hj
  have hl : (∏ j ∈ below L b, geo (u (L j))) =
      ∏ i ∈ (below L b).image σ, geo ((u ∘ A) i) := by
    rw [prod_image σ.injective.injOn]
    simp [hu]
  rw [relation, hl,
    show (∏ i ∈ below A b, lin (u (A i))) =
      ∏ i ∈ below A b, lin ((u ∘ A) i) from rfl, cancel_on _ _ _ h]
  apply vanish_prod
  rwa [card_sdiff_of_subset h, card_image_of_injective _ σ.injective]

/-- All coincidences come from earlier A labels paired to later L labels. -/
def OrderedFibers (u : ℕ → R) (A B : Finset ℕ) : Prop :=
  ∀ i j, i < j → u i = u j → i ∈ A \ B ∧ j ∈ B \ A

def leading (u : ℕ → R) (A B : Finset ℕ) (d : ℕ) : R :=
  (∏ i ∈ A, ∏ h ∈ Ico 1 i \ A, (u i - u h)) *
  (∏ j ∈ B, ∏ h ∈ Ioc j d \ B, (u j - u h))

theorem survives [IsDomain R] (u : ℕ → R) (A B : Finset ℕ) (d : ℕ)
    (hu : OrderedFibers u A B) : leading u A B d ≠ 0 := by
  unfold leading
  apply mul_ne_zero
  · apply prod_ne_zero_iff.mpr
    intro i hi
    apply prod_ne_zero_iff.mpr
    intro h hh
    apply sub_ne_zero.mpr
    intro he
    have hs := hu h i (mem_Ico.mp (mem_sdiff.mp hh).1).2 he.symm
    exact (mem_sdiff.mp hs.2).2 hi
  · apply prod_ne_zero_iff.mpr
    intro j hj
    apply prod_ne_zero_iff.mpr
    intro h hh
    apply sub_ne_zero.mpr
    intro he
    have hs := hu j h (mem_Ioc.mp (mem_sdiff.mp hh).1).1 he
    exact (mem_sdiff.mp hs.1).2 hj

end Newton

end PairedFlags

end
end CommutingLifts
