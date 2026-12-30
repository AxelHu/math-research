module
public import CommutingLifts.CollisionsLabelFlow

/-!
# Color complexes and equivariant top quotient maps for arbitrary matchings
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


open MvPolynomial Filtered Reindex

variable {A B D} {P : Matrix (Std B.V) (Std A.V) K}
    {Q : Matrix (Std D.V) (Std B.V) K}
    {c : I → Clr s} {π σ : Part s}


omit [Fintype I]
open Coordinate Motion.Arrow

namespace Flow

variable (hp : Flow A B P) (c : I → Clr s)


variable (d : ℕ)
include hp

theorem chain (n : ℕ) (x : term (A.setting c) K d n) :
    (complex (B.setting c) K).diff (deg (B.setting c)) d n (hp.grade c d n x) =
      hp.grade c d (n+1) ((complex (A.setting c) K).diff (deg (A.setting c)) d n x) := by
  have ha : (complex (A.setting c) K).Graded (deg (A.setting c)) :=
    A.grid.grade _ _ _ A.ok
  have hb : (complex (B.setting c) K).Graded (deg (B.setting c)) :=
    B.grid.grade _ _ _ B.ok
  apply (complex (B.setting c) K).push_inj (deg (B.setting c)) d _
  rw [← System.lifts _ _ _ hb,hp.realizes,hp.realizes,← System.lifts _ _ _ ha]
  exact System.chain_map _ _ (hp.compatible c) _

def top : (A.setting c).RSpace d K →ₗ[K] (B.setting c).RSpace d K :=
  Submodule.mapQ _ _ (hp.grade c d (s+1)) (by
    rintro x ⟨y,rfl⟩
    exact ⟨_,hp.chain c d s y⟩)

theorem on_class (x : term (A.setting c) K d (s+1)) :
    hp.top c d ((A.setting c).quotient d (standard A.V) K x) =
      (B.setting c).quotient d (standard B.V) K (hp.grade c d (s+1) x) := rfl

theorem equivariant (a : Perm A.V) (b : Perm B.V) (he : P * action K a = action K b * P)
    (x : (A.setting c).RSpace d K) :
    hp.top c d ((A.setting c).rep d K a x) = (B.setting c).rep d K b (hp.top c d x) := by
  obtain ⟨v,rfl⟩ := (A.setting c).surj d (standard A.V) K x
  change hp.top c d ((A.setting c).onTop d (act_nat K a) _) =
    (B.setting c).onTop d (act_nat K b) _
  rw [Grid.Setting.on_class,hp.on_class,hp.on_class,Grid.Setting.on_class]
  apply congrArg
  apply (complex (B.setting c) K).push_inj (deg (B.setting c)) d _
  rw [hp.realizes,Grid.Setting.realizes,Grid.Setting.realizes,hp.realizes]
  generalize (complex (A.setting c) K).push (deg (A.setting c)) d (s+1) v = u
  funext z
  let π := z.1.val.headD ⊤
  let w : Tab A.grid → Pol K s := fun i => u ⟨z.1,i⟩
  change ((hp.all c π).spec *ᵥ ((A.setting c).choose (act_nat K a) π *ᵥ w)) z.2 =
    ((B.setting c).choose (act_nat K b) π *ᵥ ((hp.all c π).spec *ᵥ w)) z.2
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(hp.all c π).spec_action a b he]

end Flow
end Labelled

end Collisions

end
end CommutingLifts
