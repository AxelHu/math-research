module
public import CommutingLifts.CollisionsLabelContract

/-!
# Recognizing the filtered image of each contraction from its Schur support
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


omit [Fintype I]
namespace Identification
open Filtered

variable {A B D} [CharZero K] (F : A.Identification B K)
    (d : Edge I) (hm : B.Simple d) (hp : A.Later B d)


include F hm hp

theorem local_filter (n : ℕ) {M : Motion (A.grid.Region (A.region d))
    (B.grid.Region (B.region d)) K}
    (hf : Carries (M.onWords A.V)
      (fixedSpace (restrict (A.region d) A.fresh) (A.sample K ∘ Subtype.val) A.V)
      (fixedSpace (restrict (B.region d) B.fresh) (B.sample K ∘ Subtype.val) A.V)) :
    Carries (M.onWords A.V) (two A.fresh (A.sample K) (A.edge d) A.V n)
      (two B.fresh (B.sample K) (B.edge d) A.V n) := by
  let e := inside F.tag d
  have ha := separate_inj A.base
  have hb := separate_inj B.base
  have h₁ := inj (A.region d) A.fresh ha
  have h₂ := inj (B.region d) B.fresh hb
  have hv := reduce h₁ h₂ Subtype.val_injective hf e
  let π := onePair A.fresh.c (A.edge d)
  let ρ := onePair B.fresh.c (B.edge d)
  refine promote (M := M) (e := e) h₁ h₂ ?_ A.V
  apply recognize (stable _ h₁ π _ n) (stable _ h₂ ρ _ n) (stable _ h₂ ⊥ _ 0)
    (levels_bot _ _ h₂ _ _ _) (Fintype.card_congr e).le
  · intro a ha'
    exact (local_ungraded _ B.fresh ρ hb (joined_pair _ _) (B.injective_sample K) a).symm.trans_le
      (hm a ha')
  · intro a ha'
    have hl := local_score _ A.fresh π ha (joined_pair _ _) (A.injective_sample K) n a
    have hr := local_score _ B.fresh ρ hb (joined_pair _ _) (B.injective_sample K) n a
    exact fun h => hr ▸ hp n a ha' (hl.symm ▸ h)
  · exact fun _ hu => hv (levels_bot _ _ h₁ _ _ _ hu)

theorem pair_section (n : ℕ)
    (hM : Carries (F.iso.forward.onWords A.V) (fixedSpace A.fresh (A.sample K) A.V)
      (fixedSpace B.fresh (B.sample K) A.V))
    {f : Word (A.grid.Region (A.region d)) A.V → K}
    {k : Word (A.grid.Region (A.outer d)) A.V → K}
    (hf : f ∈ two A.fresh (A.sample K) (A.edge d) A.V n)
    (hk : k ∈ fixedSpace (restrict (A.outer d) A.fresh) (A.sample K ∘ Subtype.val) A.V) :
    OnPair B.fresh (B.sample K) (B.edge d) n
      (F.iso.forward.onWords A.V *ᵥ times A.grid (A.region d) f k) := by
  intro y
  rw [contraction d F.forward k y]
  exact F.local_filter d hm hp n (contract_separated d F.forward k y hk hM) hf

end Identification
end Labelled

end Collisions

end
end CommutingLifts
