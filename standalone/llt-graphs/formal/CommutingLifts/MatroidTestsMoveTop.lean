module
public import CommutingLifts.MatroidTestsMoveGrades

/-!
# Naturality on the graded representations for each matroid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u p

open Equiv Matrix Degree Coordinate Stock Restrictions
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion Collisions.Motion.Arrow
attribute [local instance high] Collisions.Split.regionEq

namespace Move

variable {s d : ℕ} {I : Type u} [LinearOrder I] {K : Type*} [Field K]
    {R U : Type p} [SemilatticeInf R] [OrderTop R] [SemilatticeInf U] [OrderTop U]
    {A B D E : Labelled I} {P : Matrix (Std B.V) (Std A.V) K}
    {Q : Matrix (Std D.V) (Std B.V) K}
    (S : Slice K s d) (c : I → Clr s) (F : Flats s d R) (G : Flats s d U)
    (hp : Flow A B P)

variable (j : ℕ)

def top : F.Space S (A.setting c) j →ₗ[K] F.Space S (B.setting c) j :=
  Submodule.mapQ _ _ (gradedMap S c F hp j (d+1)) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,chain S c F hp j d x⟩)

theorem on_class (x : F.Term (deg (A.setting c)) j K (d+1)) :
    top S c F hp j (F.quotient S (complex (A.setting c) K) (deg (A.setting c)) j x) =
      F.quotient S (complex (B.setting c) K) (deg (B.setting c)) j
        (gradedMap S c F hp j (d+1) x) := rfl

theorem transfer (h : F.Stronger G) (x : G.Space S (A.setting c) j) :
    top S c F hp j (F.includeH S (A.setting c) G j h (standard A.V) x) =
      F.includeH S (B.setting c) G j h (standard B.V) (top S c G hp j x) := by
  obtain ⟨v,rfl⟩ := G.surj S (complex (A.setting c) K) (deg (A.setting c)) j x
  rw [on_class, Flats.includeH, Flats.includeH, Flats.inclusion_class,
    Flats.inclusion_class, on_class, natural_transfer]

theorem equivariant (a : Perm A.V) (b : Perm B.V) (he : P * action K a = action K b * P)
    (x : F.Space S (A.setting c) j) :
    top S c F hp j (F.rep S (A.setting c) j a x) =
      F.rep S (B.setting c) j b (top S c F hp j x) := by
  obtain ⟨v,rfl⟩ := F.surj S (complex (A.setting c) K) (deg (A.setting c)) j x
  change top S c F hp j (F.onTop S (A.setting c) j (act_nat K a) _) =
    F.onTop S (B.setting c) j (act_nat K b) _
  rw [Flats.on_class,on_class,on_class,Flats.on_class]
  apply congrArg
  apply F.put_inj S (complex (B.setting c) K) (deg (B.setting c)) j _
  rw [realizes,Flats.realizes,Flats.realizes,realizes]
  generalize F.put S (complex (A.setting c) K) (deg (A.setting c)) j (d+1) v = u
  funext z
  let π := F.label (z.1.val.headD ⊤)
  let w : Tab A.grid → Pol K d := fun i => u ⟨z.1,i⟩
  change (matrix S c hp π *ᵥ (Flats.matrix S (A.setting c) (act_nat K a) π *ᵥ w)) z.2 =
    (Flats.matrix S (B.setting c) (act_nat K b) π *ᵥ (matrix S c hp π *ᵥ w)) z.2
  simp only [mulVec_mulVec, matrix, Flats.matrix, ← Matrix.map_mul, (hp.all c π).spec_action a b he]

variable {L : Matrix (Std E.V) (Std A.V) K}
    {M : Matrix (Std D.V) (Std E.V) K} (hq : Flow B D Q)
    (hr : Flow A E L) (hs : Flow E D M) (he : Q * P = M * L)

include he

theorem graded_square (n : ℕ) (x : F.Term (deg (A.setting c)) j K n) :
    gradedMap S c F hq j n (gradedMap S c F hp j n x) =
      gradedMap S c F hs j n (gradedMap S c F hr j n x) := by
  apply F.put_inj S (complex (D.setting c) K) (deg (D.setting c)) j _
  simp only [realizes]
  funext e
  let v := F.put S (complex (A.setting c) K) (deg (A.setting c)) j n x
  exact congrFun (part_square S c hp hq hr hs he (F.label (e.1.val.headD ⊤))
    (fun i => v ⟨e.1,i⟩)) e.2

theorem top_square (x : F.Space S (A.setting c) j) :
    top S c F hq j (top S c F hp j x) = top S c F hs j (top S c F hr j x) := by
  obtain ⟨y,rfl⟩ := F.surj S (complex (A.setting c) K) (deg (A.setting c)) j x
  simp only [on_class, graded_square S c F hp j hq hr hs he]

end Move

end MatroidTests

end
end CommutingLifts
