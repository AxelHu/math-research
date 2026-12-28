module
public import CommutingLifts.CollisionsAlign
public import CommutingLifts.CollisionsProductBound

/-!
# Contractions to a pair are intrinsic intertwiners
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

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


open Bridge

variable (p : T → Prop) {M : Motion V W K} (ht : Tagged g h M)
    (k : Word (g.Region (Outside p)) L → K) (y : Word (h.Region (Outside p)) L)

/-- Hold the output exterior fixed and use a prescribed input exterior function.
The resulting map on the inside is again a weighted sum of bijections. -/
def contract : Motion (g.Region p) (h.Region p) K where
  J := M.J
  wt j := M.wt j * k (word (raw y ∘ inside (Outside p) (M.slot j) (ht j)))
  slot j := inside p (M.slot j) (ht j)

omit [LinearOrder L] [Fintype C] [Fintype V] [Fintype W] [Fintype H] [Fintype T] [Fintype L] in
theorem cut_relabel (e : V ≃ W) (he : ∀ v, h.tag (e v) = g.tag v) (w : Word W L) :
    cut g p (word (raw w ∘ e)) = word (raw (cut h p w) ∘ inside p e he) := rfl

omit [LinearOrder L] [Fintype C] [Fintype W] [Fintype H] [Fintype T] in
theorem contraction (f : Word (g.Region p) L → K) :
    sectionAt h p y (M.onWords L *ᵥ times g p f k) =
      (contract p ht k y).onWords L *ᵥ f := by
  funext z
  change (M.onWords L *ᵥ times g p f k) (paste h p z y) = _
  rw [Motion.apply,Motion.apply]
  dsimp only [contract]
  apply sum_congr rfl
  intro j _
  rw [times,cut_relabel p _ (ht j),cut_relabel (Outside p) _ (ht j),
    cut_paste,cut_other,mul_assoc,mul_comm (f _)]

variable {s t : ℕ} {D : g.Setting s} {E : h.Setting t} {x : T → K}

theorem contract_separated (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag)
    (hk : k ∈ fixedSpace (restrict (Outside p) D) (x ∘ Subtype.val) L)
    (hM : Carries (M.onWords L) (fixedSpace D x L) (fixedSpace E x L)) :
    Carries ((contract p ht k y).onWords L)
      (fixedSpace (restrict p D) (x ∘ Subtype.val) L)
      (fixedSpace (restrict p E) (x ∘ Subtype.val) L) := by
  intro f hf
  rw [← contraction]
  exact section_fixed p E hd hh (hM (times_fixed p D hc hg hf hk)) y

end Motion

end Collisions

end
end CommutingLifts
