module
public import CommutingLifts.CollisionsRealize

/-!
# Multiplicity-free recognition and comparison for the regular filters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W Z : Type u} {K T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]


open Virtual Types

variable {e : V ≃ W} {M : Motion V W K}
    {S : Submodule K (Std V → K)} {U R : Submodule K (Std W → K)}
    (hs : Invariant S) (ht : Invariant U) (hr : Invariant R)

theorem map_equivariant (h : Carries (M.mat e) S U) :
    h.restrict ∈ hom (act hs) (change e (act ht)) := by
  intro σ x
  exact Subtype.ext (equivariant e M σ x.val)

variable [CharZero K] {n : ℕ}

theorem recognize (hu : U ≤ R) (hn : Fintype.card V ≤ n)
    (hm : ∀ a : Fin n → ℕ, Antitone a → score (act hr) a ≤ 1)
    (hp : ∀ a : Fin n → ℕ, Antitone a → 0 < score (act hs) a → 0 < score (act ht) a)
    (h : Carries (M.mat e) S R) : Carries (M.mat e) S U := by
  obtain ⟨P,hP⟩ := Types.retract (change_hom e (subaction ht hr hu))
    (Submodule.inclusion_injective hu)
  intro x hx
  obtain ⟨y,hy⟩ := Types.contains hn P (fun a ha => by rw [change_score]; exact hm a ha)
    (fun a ha => by rw [change_score]; exact hp a ha) (map_equivariant hs hr h) ⟨x,hx⟩
  rw [hP] at hy
  have he : M.mat e *ᵥ x = y.val := congrArg Subtype.val hy
  exact he.symm ▸ y.property

theorem score_le (h : Carries (M.mat e) S U) (hi : Function.Injective (M.mat e).mulVec)
    {a : Fin n → ℕ} (ha : Antitone a) : score (act hs) a ≤ score (act ht) a := by
  rw [← change_score e (act ht)]
  exact embedding (map_equivariant hs ht h)
    (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))) ha

end Motion

end Collisions

end
end CommutingLifts
