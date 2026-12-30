module
public import CommutingLifts.CollisionsLabelIdentify

/-!
# Composition preserves the support on matched boxes and the actual regular matrices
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
open Regular

variable {V W Z : Type u} {K : Type*} [Field K] [LinearOrder V] [LinearOrder W] [LinearOrder Z]
    [Fintype V] [Fintype W] [Fintype Z]

def follow (M : Motion V W K) (N : Motion W Z K) : Motion V Z K where
  J := N.J × M.J
  wt j := N.wt j.1 * M.wt j.2
  slot j := (M.slot j.2).trans (N.slot j.1)

omit [LinearOrder Z] [Fintype Z] in
theorem multiply (M : Motion V W K) (N : Motion W Z K) (e : V ≃ W) (f : W ≃ Z) :
    (M.follow N).mat (e.trans f) = N.mat f * M.mat e := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  funext z
  obtain ⟨τ,rfl⟩ := (std Z).surjective z
  rw [Motion.eval,Motion.eval]
  simp_rw [Motion.eval,Finset.mul_sum]
  dsimp only [follow]
  erw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

end Motion


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


variable {A B D}
omit [Fintype I] [LinearOrder I]

theorem Preserves.follow {M : Motion A.V B.V K} {N : Motion B.V D.V K}
    (h : Preserves A B M) (k : Preserves B D N) : Preserves A D (M.follow N) :=
  fun j v => (k j.1 (M.slot j.2 v)).trans (h j.2 v)

namespace Identification

variable (F : A.Identification B K) (G : B.Identification D K)

def trans : A.Identification D K where
  e := F.e.trans G.e
  tag v := (G.tag _).trans (F.tag v)
  iso := {
    forward := F.iso.forward.follow G.iso.forward
    back := G.iso.back.follow F.iso.back
    fwd := by rw [Motion.multiply]; exact G.iso.fwd.comp F.iso.fwd
    inv := by
      rw [show (F.e.trans G.e).symm = G.e.symm.trans F.e.symm from rfl,Motion.multiply]
      exact F.iso.inv.comp G.iso.inv
    left := by
      intro x
      rw [show (F.e.trans G.e).symm = G.e.symm.trans F.e.symm from rfl,Motion.multiply,Motion.multiply,← mulVec_mulVec,
        ← mulVec_mulVec,G.iso.left,F.iso.left]
    right := by
      intro x
      rw [show (F.e.trans G.e).symm = G.e.symm.trans F.e.symm from rfl,Motion.multiply,Motion.multiply,← mulVec_mulVec,
        ← mulVec_mulVec,F.iso.right,G.iso.right]
  }
  forward := Preserves.follow F.forward G.forward
  back := Preserves.follow G.back F.back

theorem trans_mat : (F.trans G).mat = G.mat * F.mat :=
  Motion.multiply F.iso.forward G.iso.forward F.e G.e

end Identification
end Labelled

end Collisions

end
end CommutingLifts
