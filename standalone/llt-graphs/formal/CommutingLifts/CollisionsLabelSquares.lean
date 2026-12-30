module
public import CommutingLifts.CollisionsLabelChain

/-!
# Commuting squares descend to the actual graded cochains and cumulants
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


variable {E : Labelled I} {R : Matrix (Std E.V) (Std A.V) K}
    {S : Matrix (Std D.V) (Std E.V) K}
    (hq : Flow B D Q) (hr : Flow A E R) (hs : Flow E D S) (he : Q * P = S * R)
    (d : ℕ)

include hp hq hr hs he

theorem part_square (π : Part s) (x : Tab A.grid → Pol K s) :
    hq.partMap c π (hp.partMap c π x) = hs.partMap c π (hr.partMap c π x) := by
  change (hq.all c π).spec *ᵥ ((hp.all c π).spec *ᵥ x) =
    (hs.all c π).spec *ᵥ ((hr.all c π).spec *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,← CarriesAt.spec_comp,← CarriesAt.spec_comp,
    CarriesAt.spec_congr _ _ he]

theorem graded_square (n : ℕ) (x : term (A.setting c) K d n) :
    hq.grade c d n (hp.grade c d n x) = hs.grade c d n (hr.grade c d n x) := by
  apply (complex (D.setting c) K).push_inj (deg (D.setting c)) d _
  rw [hq.realizes,hs.realizes,hp.realizes,hr.realizes]
  funext e
  let v := (complex (A.setting c) K).push (deg (A.setting c)) d n x
  exact congrFun (hp.part_square c hq hr hs he (e.1.val.headD ⊤) (fun j => v ⟨e.1,j⟩)) e.2

theorem top_square (x : (A.setting c).RSpace d K) :
    hq.top c d (hp.top c d x) = hs.top c d (hr.top c d x) := by
  obtain ⟨y,rfl⟩ := (A.setting c).surj d (standard A.V) K x
  rw [hp.on_class,hr.on_class,hq.on_class,hs.on_class,hp.graded_square c hq hr hs he]

omit hq hr hs he in
theorem part_bijective (π : Part s) {U : Matrix (Std A.V) (Std B.V) K}
    (hu : CarriesAt B A U c π) (hl : U * P = 1) (hr : P * U = 1) :
    Function.Bijective (hp.partMap c π) := by
  have h1 : Function.LeftInverse hu.spec.mulVec (hp.partMap c π) := by
    intro x
    change hu.spec *ᵥ ((hp.all c π).spec *ᵥ x) = _
    rw [mulVec_mulVec,hu.spec_undo _ hl,Matrix.one_mulVec]
  have h2 : Function.RightInverse hu.spec.mulVec (hp.partMap c π) := by
    intro x
    change (hp.all c π).spec *ᵥ (hu.spec *ᵥ x) = _
    rw [mulVec_mulVec,(hp.all c π).spec_undo _ hr,Matrix.one_mulVec]
  exact ⟨h1.injective,h2.surjective⟩

end Flow
end Labelled

end Collisions

end
end CommutingLifts
