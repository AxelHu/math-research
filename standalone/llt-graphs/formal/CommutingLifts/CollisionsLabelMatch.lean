module
public import CommutingLifts.CollisionsLabelFactors

/-!
# Individual LLT values supply local intertwiners in any matching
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


def SameSingles := ∀ i : I, ∀ m, A.base.llt (A.slot i) m = B.base.llt (B.slot i) m

omit [Fintype I] [LinearOrder I] in
theorem SameSingles.flip {A B : Labelled I} (h : SameSingles A B) : SameSingles B A :=
  fun i l => (h i l).symm

omit [Fintype I] [LinearOrder I] in
theorem SameSingles.chain {A B D : Labelled I} (h : SameSingles A B) (k : SameSingles B D) :
    SameSingles A D := fun i l => (h i l).trans (k i l)

omit [Fintype I] [LinearOrder I] in
theorem single_size (h : SameSingles A B) (i : I) :
    Fintype.card (A.Bin i) = Fintype.card (B.Bin i) := by
  obtain ⟨n,w,hw⟩ := exists_word (A.slot i) A.grid
  have hv := present A.base (A.slot i) n w hw
  rw [h i] at hv
  by_contra hne
  exact hv (Alternant.outside B.base.term (Alternant.freq w) (by
    rw [Alternant.mass]
    exact hne))

def matchBoxes (h : SameSingles A B) : Match A B :=
  fun i => Fintype.equivOfCardEq (A.single_size B h i)

abbrev atSite (K : Type*) [Field K] (i : I) := localSpace A.fresh (A.sample K) (A.name i)

structure Identification (K : Type*) [Field K] where
  e : A.V ≃ B.V
  tag : ∀ v, B.mark (e v) = A.mark v
  iso : Agreement e (A.origin K) (B.origin K)
  forward : Preserves A B iso.forward
  back : Preserves B A iso.back

variable {A B D}

theorem combine (M : Family A B K)
    (hs : ∀ i, Carries ((M i).onWords L)
      (fixedSpace (restrict (A.slot i) A.fresh) (A.sample K ∘ Subtype.val) L)
      (fixedSpace (restrict (B.slot i) B.fresh) (B.sample K ∘ Subtype.val) L)) :
    Carries ((assemble M).onWords L) (fixedSpace A.fresh (A.sample K) L)
      (fixedSpace B.fresh (B.sample K) L) := by
  intro v hv
  apply (singles B.fresh (separate_inj B.base) B.onto _).mpr
  intro t
  obtain ⟨i,rfl⟩ := B.name.surjective t
  intro y
  change sectionAt B.grid (B.slot i) y _ ∈
    fixedSpace (restrict (B.slot i) B.fresh) (B.sample K ∘ Subtype.val) L
  rw [sections M i y v]
  exact Submodule.sum_mem _ (fun a _ =>
    Submodule.smul_mem _ _ (hs i (on_site A.fresh (separate_inj A.base) A.onto hv (A.name i) a)))

variable [CharZero K]

omit [Fintype I] [LinearOrder I] in
theorem match_local (h : SameSingles A B) (i : I) :
    Nonempty (Agreement (A.matchBoxes B h i) (A.atSite K i) (B.atSite K i)) := by
  have ha := separate_inj A.base
  have hb := separate_inj B.base
  apply match_summands _ (stable _ (inj (A.slot i) A.fresh ha) ⊥ (A.sample K ∘ Subtype.val) 0)
    (stable _ (inj (B.slot i) B.fresh hb) ⊥ (B.sample K ∘ Subtype.val) 0) le_rfl
  intro a _
  have hs := local_ungraded (A.slot i) A.fresh ⊥ ha (joined_site A.fresh (A.name i))
    (A.injective_sample K) a
  have ht := local_ungraded (B.slot i) B.fresh ⊥ hb (joined_site B.fresh (B.name i))
    (B.injective_sample K) a
  rw [separate_llt,h i] at hs
  rw [separate_llt] at ht
  exact hs.symm.trans ht

end Labelled

end Collisions

end
end CommutingLifts
