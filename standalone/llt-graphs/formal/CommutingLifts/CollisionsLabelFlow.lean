module
public import CommutingLifts.CollisionsLabelSpec

/-!
# The finite-degree summands of a simultaneous filtration comparison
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


/-- A comparison of pair filtrations, independently of a choice of colors. -/
structure Flow (A B : Labelled I) (P : Matrix (Std B.V) (Std A.V) K) : Prop where
  ground : Carries P (A.origin K) (B.origin K)
  pair : ∀ d : Edge I, ∀ j, Carries P (A.filtration K d j) (B.filtration K d j)


omit [Fintype I]
open Coordinate Motion.Arrow

namespace Flow

variable (hp : Flow A B P) (c : I → Clr s)


theorem all (hp : Flow A B P) (c : I → Clr s) (π : Part s) : CarriesAt A B P c π :=
  ⟨hp.ground,fun d _ => hp.pair d⟩

theorem comp (hq : Flow B D Q) (hp : Flow A B P) : Flow A D (Q * P) :=
  ⟨hq.ground.comp hp.ground,fun d j => (hq.pair d j).comp (hp.pair d j)⟩

def partMap (hp : Flow A B P) (c : I → Clr s) (π : Part s) :
    (Tab A.grid → Pol K s) →ₗ[K] (Tab B.grid → Pol K s) :=
  (hp.all c π).spec.mulVecLin.restrictScalars K

def localMap (hp : Flow A B P) (c : I → Clr s) (π : Part s) :=
  (hp.partMap c π).toAddMonoidHom

include hp in
theorem compatible : (complex (A.setting c) K).Compatible (complex (B.setting c) K)
    (hp.localMap c) := by
  intro π x
  change _ *ᵥ ((hp.all c π).spec *ᵥ x) = (hp.all c ⊥).spec *ᵥ _
  rw [mulVec_mulVec,mulVec_mulVec,(hp.all c π).spec_natural _ _]

def cochain (hp : Flow A B P) (c : I → Clr s) (n : ℕ) :
    (complex (A.setting c) K).diagram.Vec n →ₗ[K] (complex (B.setting c) K).diagram.Vec n where
  toFun := (complex (A.setting c) K).applyAt (complex (B.setting c) K) (hp.localMap c)
  map_add' v u := by
    funext e
    let π := e.1.val.headD ⊤
    exact congrFun (map_add (hp.partMap c π) (fun i => v ⟨e.1,i⟩) (fun i => u ⟨e.1,i⟩)) e.2
  map_smul' r v := by
    funext e
    let π := e.1.val.headD ⊤
    exact congrFun (map_smul (hp.partMap c π) r (fun i => v ⟨e.1,i⟩)) e.2

variable (d : ℕ)
include hp

def grade (n : ℕ) : term (A.setting c) K d n →ₗ[K] term (B.setting c) K d n :=
  ((complex (B.setting c) K).pull (deg (B.setting c)) d n).comp
    ((hp.cochain c n).comp ((complex (A.setting c) K).push (deg (A.setting c)) d n))

theorem commute (n : ℕ) (x : (complex (A.setting c) K).diagram.Vec n) :
    (complex (B.setting c) K).applyAt (complex (B.setting c) K)
      (System.part (deg (B.setting c)) d) (hp.cochain c n x) =
      hp.cochain c n ((complex (A.setting c) K).applyAt (complex (A.setting c) K)
        (System.part (deg (A.setting c)) d) x) := by
  funext e
  exact Degree.preserve (hp.all c (e.1.val.headD ⊤)).spec_degree d (fun i => x ⟨e.1,i⟩) e.2

theorem realizes (n : ℕ) (x : term (A.setting c) K d n) :
    (complex (B.setting c) K).push (deg (B.setting c)) d n (hp.grade c d n x) =
      hp.cochain c n ((complex (A.setting c) K).push (deg (A.setting c)) d n x) := by
  rw [grade,LinearMap.comp_apply,LinearMap.comp_apply,System.pushed,hp.commute,← System.pushed,
    System.recover]

theorem retracts (n : ℕ) (x : (complex (A.setting c) K).diagram.Vec n) :
    (complex (B.setting c) K).pull (deg (B.setting c)) d n (hp.cochain c n x) =
      hp.grade c d n ((complex (A.setting c) K).pull (deg (A.setting c)) d n x) := by
  apply (complex (B.setting c) K).push_inj (deg (B.setting c)) d _
  rw [hp.realizes,System.pushed,System.pushed,hp.commute]

end Flow
end Labelled

end Collisions

end
end CommutingLifts
