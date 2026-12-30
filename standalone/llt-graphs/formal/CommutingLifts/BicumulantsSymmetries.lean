module
public import CommutingLifts.BicumulantsShape

/-!
# Movements of equal-height columns and equal-length rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv
namespace Shape

variable {B C H : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  (S : Shape B C H)

def feet (i : C) := univ.filter fun j => ∃ a, S.col a = i ∧ S.row a = j
def height (i : C) := (S.feet i).card

def transpose : Shape B H C where
  col := S.row
  row := S.col
  unique := fun hr hc => S.unique hc hr
  lower := fun a i j hi hj => by
    obtain ⟨b,hb,hb'⟩ := S.lower a j i hj hi
    exact ⟨b,hb',hb⟩

def width := S.transpose.height

omit [Fintype C] in
theorem mono_feet {i j : C} (h : i ≤ j) : S.feet j ⊆ S.feet i := by
  intro k hk
  obtain ⟨a,rfl,rfl⟩ := (mem_filter.mp hk).2
  exact mem_filter.mpr ⟨mem_univ _,S.lower a i _ h le_rfl⟩

omit [Fintype C] in
theorem same_feet {i j : C} (h : S.height i = S.height j) : S.feet i = S.feet j := by
  rcases le_total i j with h' | h'
  · exact (eq_of_subset_of_card_le (S.mono_feet h') h.le).symm
  · exact eq_of_subset_of_card_le (S.mono_feet h') h.ge

omit [Fintype C] in
theorem relocate (a : B) (i : C) (hi : S.height i = S.height (S.col a)) :
    ∃ b, S.col b = i ∧ S.row b = S.row a := by
  have he : S.row a ∈ S.feet i := by
    rw [S.same_feet hi]
    exact mem_filter.mpr ⟨mem_univ _,a,rfl,rfl⟩
  exact (mem_filter.mp he).2

theorem move [Fintype B] (π : Perm C) (ρ : Perm H)
    (hx : ∀ i, S.height (π i) = S.height i)
    (hy : ∀ j, S.width (ρ j) = S.width j) :
    ∃ σ : Perm B, (∀ a, S.col (σ a) = π (S.col a)) ∧ (∀ a, S.row (σ a) = ρ (S.row a)) := by
  have hs (a : B) : ∃ b, S.col b = π (S.col a) ∧ S.row b = ρ (S.row a) := by
    obtain ⟨c,hc,hc'⟩ := S.relocate a _ (hx _)
    obtain ⟨b,hb,hb'⟩ := S.transpose.relocate c _ (hy (S.row c))
    exact ⟨b,hb'.trans hc,hb.trans (congrArg ρ hc')⟩
  choose f hf hf' using hs
  have hi : Function.Injective f := by
    intro a b he
    apply S.unique
    · apply π.injective
      rw [← hf,← hf,he]
    · apply ρ.injective
      rw [← hf',← hf',he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf,hf'⟩

end Shape

end Bicumulants

end
end CommutingLifts
