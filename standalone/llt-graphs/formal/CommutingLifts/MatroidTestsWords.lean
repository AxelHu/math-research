module
public import CommutingLifts.MatroidTestsGrade
public import CommutingLifts.CumulantsNatural

/-!
# Naturality of word matrices under the simultaneous slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix Degree Coordinate Grid Stock
namespace Flats

variable {s d : ℕ} {K : Type*} [Field K]
    {V C T : Type*} [Fintype V] [Fintype C] [Fintype T]
    [LinearOrder V] [LinearOrder C] [LinearOrder T]
    {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    [LinearOrder L] [LinearOrder M] [LinearOrder N]
    {R U : Type*} [SemilatticeInf R] [OrderTop R] [SemilatticeInf U] [OrderTop U]
    {g : Grid V C T} (S : Slice K s d) (D : g.Setting s)
    (F : Flats s d R) (G : Flats s d U)
    {A : Stock V L} {B : Stock V M} {Z : Stock V N}
    {P : Matrix B.Word A.Word K} {Q : Matrix Z.Word B.Word K}


open Restrictions

def matrix (hP : A.Natural B P) (a : Part s) := (D.choose hP a).map S.subst

def act (hP : A.Natural B P) (a : Part s) :
    (g.Tableau A → Pol K d) →+ (g.Tableau B → Pol K d) :=
  (matrix S D hP a).mulVecLin.toAddMonoidHom

theorem matrix_degree (hP : A.Natural B P) (a : Part s) (i j) :
    slice (D.w B a i) (D.w A a j) (matrix S D hP a i j) = matrix S D hP a i j := by
  rw [matrix,Matrix.map_apply,S.map_slice,D.choose_degree]

theorem compatible (hP : A.Natural B P) :
    Compatible S (D.F A K) (D.F B K) (act S D hP) := by
  intro a x
  change _ *ᵥ (matrix S D hP a *ᵥ x) = matrix S D hP ⊥ *ᵥ _
  rw [mulVec_mulVec, mulVec_mulVec, Slice.matrix, matrix, Slice.matrix, matrix,
    ← Matrix.map_mul, ← Matrix.map_mul, D.choose_commutes]

def cochain (hP : A.Natural B P) (n : ℕ) :
    (F.diagram S (D.F A K)).Vec n →ₗ[K] (F.diagram S (D.F B K)).Vec n where
  toFun := F.applyAt S _ _ (act S D hP)
  map_add' x y := by
    funext e
    let a := F.label (e.1.val.headD ⊤)
    exact congrFun (map_add (act S D hP a) (fun i => x ⟨e.1,i⟩) (fun i => y ⟨e.1,i⟩)) e.2
  map_smul' r x := by
    funext e
    let a := F.label (e.1.val.headD ⊤)
    exact congrFun (map_smul ((matrix S D hP a).mulVecLin.restrictScalars K) r
      (fun i => x ⟨e.1,i⟩)) e.2

variable (j : ℕ)

def gradedMap (hP : A.Natural B P) (n : ℕ) :
    F.Term (D.w A) j K n →ₗ[K] F.Term (D.w B) j K n :=
  (F.get S (D.F B K) (D.w B) j n).comp
    ((F.cochain S D hP n).comp (F.put S (D.F A K) (D.w A) j n))

theorem comm_project (hP : A.Natural B P) (n : ℕ) (x : (F.diagram S (D.F A K)).Vec n) :
    F.applyAt S (D.F B K) (D.F B K) (cut d K (D.w B) j) (F.cochain S D hP n x) =
      F.cochain S D hP n (F.applyAt S (D.F A K) (D.F A K) (cut d K (D.w A) j) x) := by
  funext e
  exact Degree.preserve (matrix_degree S D hP (F.label (e.1.val.headD ⊤))) j
    (fun i => x ⟨e.1,i⟩) e.2

theorem realizes (hP : A.Natural B P) (n : ℕ) (x : F.Term (D.w A) j K n) :
    F.put S (D.F B K) (D.w B) j n (F.gradedMap S D j hP n x) =
      F.cochain S D hP n (F.put S (D.F A K) (D.w A) j n x) := by
  rw [gradedMap,LinearMap.comp_apply,LinearMap.comp_apply,F.truncateAt,
    F.comm_project,← F.truncateAt,F.recover]

theorem chain (hP : A.Natural B P) (n : ℕ) (x : F.Term (D.w A) j K n) :
    F.diff S (D.F B K) (D.w B) j n (F.gradedMap S D j hP n x) =
      F.gradedMap S D j hP (n+1) (F.diff S (D.F A K) (D.w A) j n x) := by
  have ha : (D.F A K).Graded (D.w A) := g.grade A D.c D.b D.ok
  have hb : (D.F B K).Graded (D.w B) := g.grade B D.c D.b D.ok
  apply F.put_inj S (D.F B K) (D.w B) j
  rw [← F.lifts S _ _ _ hb,F.realizes,F.realizes,← F.lifts S _ _ _ ha]
  exact F.apply_boundary S _ _ (compatible S D hP) _

theorem natural_transfer (hP : A.Natural B P) (n : ℕ) (x : G.Term (D.w A) j K n) :
    F.gradedMap S D j hP n (F.transfer S (D.F A K) G (D.w A) j n x) =
      F.transfer S (D.F B K) G (D.w B) j n (G.gradedMap S D j hP n x) := by
  have ha : (D.F A K).Graded (D.w A) := g.grade A D.c D.b D.ok
  have hb : (D.F B K).Graded (D.w B) := g.grade B D.c D.b D.ok
  apply F.put_inj S (D.F B K) (D.w B) j
  rw [F.realizes,F.put_transfer S _ _ _ _ ha,F.put_transfer S _ _ _ _ hb,G.realizes]
  exact F.apply_pull S _ _ G (compatible S D hP) _

end Flats

end MatroidTests

end
end CommutingLifts
