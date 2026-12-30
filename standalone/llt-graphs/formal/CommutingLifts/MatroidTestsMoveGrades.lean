module
public import CommutingLifts.MatroidTestsMove

/-!
# The comparison commutes with the differential and with a change of flats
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

def cochain (n : ℕ) :
    (F.diagram S (complex (A.setting c) K)).Vec n →ₗ[K]
      (F.diagram S (complex (B.setting c) K)).Vec n where
  toFun := F.applyAt S _ _ (localMap S c hp)
  map_add' x y := by
    funext e
    let a := F.label (e.1.val.headD ⊤)
    exact congrFun (map_add (localMap S c hp a) (fun i => x ⟨e.1,i⟩) (fun i => y ⟨e.1,i⟩)) e.2
  map_smul' r x := by
    funext e
    let a := F.label (e.1.val.headD ⊤)
    exact congrFun (map_smul ((matrix S c hp a).mulVecLin.restrictScalars K) r
      (fun i => x ⟨e.1,i⟩)) e.2

variable (j : ℕ)

def gradedMap (n : ℕ) :
    F.Term (deg (A.setting c)) j K n →ₗ[K] F.Term (deg (B.setting c)) j K n :=
  (F.get S (complex (B.setting c) K) (deg (B.setting c)) j n).comp
    ((cochain S c F hp n).comp (F.put S (complex (A.setting c) K) (deg (A.setting c)) j n))

theorem comm_project (n : ℕ) (x : (F.diagram S (complex (A.setting c) K)).Vec n) :
    F.applyAt S (complex (B.setting c) K) (complex (B.setting c) K)
        (Flats.cut d K (deg (B.setting c)) j) (cochain S c F hp n x) =
      cochain S c F hp n (F.applyAt S (complex (A.setting c) K) (complex (A.setting c) K)
        (Flats.cut d K (deg (A.setting c)) j) x) := by
  funext e
  exact Degree.preserve (graded S c hp (F.label (e.1.val.headD ⊤))) j
    (fun i => x ⟨e.1,i⟩) e.2

theorem realizes (n : ℕ) (x : F.Term (deg (A.setting c)) j K n) :
    F.put S (complex (B.setting c) K) (deg (B.setting c)) j n (gradedMap S c F hp j n x) =
      cochain S c F hp n (F.put S (complex (A.setting c) K) (deg (A.setting c)) j n x) := by
  rw [gradedMap,LinearMap.comp_apply,LinearMap.comp_apply,F.truncateAt,
    comm_project,← F.truncateAt,F.recover]

theorem chain (n : ℕ) (x : F.Term (deg (A.setting c)) j K n) :
    F.diff S (complex (B.setting c) K) (deg (B.setting c)) j n (gradedMap S c F hp j n x) =
      gradedMap S c F hp j (n+1) (F.diff S (complex (A.setting c) K) (deg (A.setting c)) j n x) := by
  have ha : (complex (A.setting c) K).Graded (deg (A.setting c)) := A.grid.grade _ _ _ A.ok
  have hb : (complex (B.setting c) K).Graded (deg (B.setting c)) := B.grid.grade _ _ _ B.ok
  apply F.put_inj S (complex (B.setting c) K) (deg (B.setting c)) j
  rw [← F.lifts S _ _ _ hb,realizes,realizes,← F.lifts S _ _ _ ha]
  exact F.apply_boundary S _ _ (compatible S c hp) _

theorem natural_transfer (n : ℕ) (x : G.Term (deg (A.setting c)) j K n) :
    gradedMap S c F hp j n (F.transfer S (complex (A.setting c) K) G (deg (A.setting c)) j n x) =
      F.transfer S (complex (B.setting c) K) G (deg (B.setting c)) j n (gradedMap S c G hp j n x) := by
  have ha : (complex (A.setting c) K).Graded (deg (A.setting c)) := A.grid.grade _ _ _ A.ok
  have hb : (complex (B.setting c) K).Graded (deg (B.setting c)) := B.grid.grade _ _ _ B.ok
  apply F.put_inj S (complex (B.setting c) K) (deg (B.setting c)) j
  rw [realizes,F.put_transfer S _ _ _ _ ha,F.put_transfer S _ _ _ _ hb,realizes]
  exact F.apply_pull S _ _ G (compatible S c hp) _

theorem retracts (n : ℕ) (x : (F.diagram S (complex (A.setting c) K)).Vec n) :
    F.get S (complex (B.setting c) K) (deg (B.setting c)) j n (cochain S c F hp n x) =
      gradedMap S c F hp j n (F.get S (complex (A.setting c) K) (deg (A.setting c)) j n x) := by
  apply F.put_inj S (complex (B.setting c) K) (deg (B.setting c)) j
  rw [realizes,F.truncateAt,F.truncateAt,comm_project]

end Move

end MatroidTests

end
end CommutingLifts
