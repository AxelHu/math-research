module
public import CommutingLifts.CollisionsLabelMatch

/-!
# Matching single-piece data supply one identification for every pair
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


theorem identify [CharZero K] (he : SameSingles A B) :
    Nonempty (A.Identification B K) := by
  let f := A.matchBoxes B he
  let C : ∀ i, Agreement (f i) (A.atSite K i) (B.atSite K i) :=
    fun i => Classical.choice (match_local he i)
  let M : Family A B K := fun i => (C i).forward
  let N : Family B A K := fun i => (C i).back
  let e := unpack f
  have ht : ∀ v : Word A.V A.V → K,
      (assemble N).onWords A.V *ᵥ ((assemble M).onWords A.V *ᵥ v) = v :=
    inverse M N (fun i => promote_left (C i).left)
  have hr : ∀ v : Word B.V B.V → K,
      (assemble M).onWords B.V *ᵥ ((assemble N).onWords B.V *ᵥ v) = v :=
    inverse N M (fun i => promote_left (e := (f i).symm) (C i).right)
  have ha := separate_inj A.base
  have hb := separate_inj B.base
  have hM := combine M (L := A.V) fun i =>
    promote (inj (A.slot i) A.fresh ha) (inj (B.slot i) B.fresh hb) (C i).fwd A.V
  have hN := combine N (L := B.V) fun i =>
    promote (inj (B.slot i) B.fresh hb) (inj (A.slot i) A.fresh ha) (C i).inv B.V
  exact ⟨e,unpack_tag f,⟨assemble M,assemble N,reduce ha hb Function.injective_id hM e,
    reduce hb ha Function.injective_id hN e.symm,
    reduce_left Function.injective_id ht e,reduce_left Function.injective_id hr e.symm⟩,
    preserves_labels M,preserves_labels N⟩

namespace Identification

variable {A B D} (F : A.Identification B K)
omit [Fintype I] [LinearOrder I]

def reverse : B.Identification A K where
  e := F.e.symm
  tag v := (F.tag (F.e.symm v)).symm.trans (congrArg B.mark (F.e.apply_symm_apply v))
  iso := ⟨F.iso.back,F.iso.forward,F.iso.inv,F.iso.fwd,F.iso.right,F.iso.left⟩
  forward := F.back
  back := F.forward

def mat := F.iso.forward.mat F.e

theorem inv : F.reverse.mat * F.mat = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  exact F.iso.left _

theorem rev : F.mat * F.reverse.mat = 1 := F.reverse.inv

theorem action_eq (σ : Perm A.V) :
    F.mat * action K σ = action K (F.e.permCongr σ) * F.mat := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact Motion.equivariant F.e F.iso.forward σ _

end Identification
end Labelled

end Collisions

end
end CommutingLifts
