module
public import CommutingLifts.CollisionsLabelOrder

/-!
# Contracting an arbitrary matching across the complement of a named pair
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
abbrev outer (d : Edge I) := Outside (A.region d)

variable {A B D} {e : A.V ≃ B.V} (he : ∀ i, B.mark (e i) = A.mark i)
    (d : Edge I) {M : Motion A.V B.V K} (ht : Preserves A B M)
    (k : Word (A.grid.Region (A.outer d)) L → K)
    (y : Word (B.grid.Region (B.outer d)) L)

def outside : A.grid.Region (A.outer d) ≃ B.grid.Region (B.outer d) :=
  Equiv.subtypeEquiv e (fun i => not_congr (inside_pair he d i))

def contract : Motion (A.grid.Region (A.region d)) (B.grid.Region (B.region d)) K where
  J := M.J
  wt j := M.wt j * k (word (raw y ∘ outside (ht j) d))
  slot j := inside (ht j) d

include he in
omit [Fintype L] [LinearOrder L] in
theorem inner_cut (w : Word B.V L) :
    cut A.grid (A.region d) (word (raw w ∘ e)) =
      word (raw (cut B.grid (B.region d) w) ∘ inside he d) := rfl

include he in
omit [Fintype L] [LinearOrder L] in
theorem outer_cut (w : Word B.V L) :
    cut A.grid (A.outer d) (word (raw w ∘ e)) =
      word (raw (cut B.grid (B.outer d) w) ∘ outside he d) := rfl

omit [LinearOrder L] in
theorem contraction (f : Word (A.grid.Region (A.region d)) L → K) :
    sectionAt B.grid (B.region d) y (M.onWords L *ᵥ times A.grid (A.region d) f k) =
      (contract d ht k y).onWords L *ᵥ f := by
  funext z
  change (M.onWords L *ᵥ times A.grid (A.region d) f k) (paste B.grid (B.region d) z y) = _
  rw [Motion.apply,Motion.apply]
  dsimp only [contract]
  apply sum_congr rfl
  intro j _
  rw [times,inner_cut (ht j) d,outer_cut (ht j) d,cut_paste,cut_other,mul_assoc,mul_comm (f _)]

theorem contract_separated
    (hk : k ∈ fixedSpace (restrict (A.outer d) A.fresh) (A.sample K ∘ Subtype.val) L)
    (hM : Carries (M.onWords L) (fixedSpace A.fresh (A.sample K) L)
      (fixedSpace B.fresh (B.sample K) L)) :
    Carries ((contract d ht k y).onWords L)
      (fixedSpace (restrict (A.region d) A.fresh) (A.sample K ∘ Subtype.val) L)
      (fixedSpace (restrict (B.region d) B.fresh) (B.sample K ∘ Subtype.val) L) := by
  intro f hf
  rw [← contraction]
  exact section_fixed _ B.fresh (separate_inj B.base) B.onto
    (hM (times_fixed _ A.fresh (separate_inj A.base) A.onto hf hk)) y

end Labelled

end Collisions

end
end CommutingLifts
