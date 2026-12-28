module
public import CommutingLifts.CollisionsOffsite

/-!
# Compatible identification of all separated spaces from one-piece LLT values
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


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Bridge

include hc hd hg hh in
theorem combine (M : Family g h K)
    (hs : ∀ i, Carries ((M i).onWords L)
      (fixedSpace (restrict (site i) D) (x ∘ Subtype.val) L)
      (fixedSpace (restrict (site i) E) (x ∘ Subtype.val) L)) :
    Carries ((assemble M).onWords L) (fixedSpace D x L) (fixedSpace E x L) := by
  intro v hv
  apply (singles E hd hh _).mpr
  intro i y
  rw [sections]
  exact Submodule.sum_mem _ (fun a _ =>
    Submodule.smul_mem _ _ (hs i (on_site D hc hg hv i a)))

abbrev ground := piece D ⊥ x 0

abbrev localSpace (i : T) := ground (restrict (site i) D) (x ∘ Subtype.val)

/-- A single ambient isomorphism and its support properties for all cuts. -/
structure Alignment where
  e : V ≃ W
  tag : ∀ i, h.tag (e i) = g.tag i
  iso : Agreement e (ground D x) (ground E x)
  forward : Tagged g h iso.forward
  back : Tagged h g iso.back

def SameSingles := ∀ (i : T) (m : ℕ), D.llt (site i) m = E.llt (site i) m

include hc hd hg hh in
theorem aligned_of_local [CharZero K] (f : Matching g h)
    (A : ∀ i, Agreement (f i) (localSpace D x i) (localSpace E x i)) :
    Nonempty (Alignment D E x) := by
  let M : Family g h K := fun i => (A i).forward
  let N : Family h g K := fun i => (A i).back
  let e := glue f
  have ht : ∀ v : Word V V → K,
      (assemble N).onWords V *ᵥ ((assemble M).onWords V *ᵥ v) = v :=
    inverse M N (fun i => promote_left (A i).left)
  have hr : ∀ v : Word W W → K,
      (assemble M).onWords W *ᵥ ((assemble N).onWords W *ᵥ v) = v :=
    inverse N M (fun i => promote_left (e := (f i).symm) (A i).right)
  have hM := combine D E hc hd hg hh x M (L := V) fun i =>
    promote (inj (site i) D hc) (inj (site i) E hd) (A i).fwd V
  have hN := combine E D hd hc hh hg x N (L := W) fun i =>
    promote (inj (site i) E hd) (inj (site i) D hc) (A i).inv W
  exact ⟨e,glue_tag f,⟨assemble M,assemble N,reduce hc hd Function.injective_id hM e,
    reduce hd hc Function.injective_id hN e.symm,
    reduce_left Function.injective_id ht e,reduce_left Function.injective_id hr e.symm⟩,
    tagged M,tagged N⟩

include hc hd hg hh in
/-- One match suffices for every pair and every degree. -/
theorem align [CharZero K] (hx : Function.Injective x) (f : Matching g h)
    (he : SameSingles D E) : Nonempty (Alignment D E x) := by
  apply aligned_of_local D E hc hd hg hh x f
  intro i
  apply Classical.choice
  apply match_summands (f i) (stable _ (inj (site i) D hc) ⊥ (x ∘ Subtype.val) 0)
    (stable _ (inj (site i) E hd) ⊥ (x ∘ Subtype.val) 0) le_rfl
  intro a _
  have hs := local_ungraded (site i) D ⊥ hc (joined_site D i) hx a
  rw [he,local_ungraded (site i) E ⊥ hd (joined_site E i) hx] at hs
  exact hs.symm

end Motion

end Collisions

end
end CommutingLifts
