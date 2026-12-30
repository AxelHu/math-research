module
public import CommutingLifts.MatroidTestsWords
public import CommutingLifts.MatroidTestsEuler

/-!
# Composition, addition and intertwining on the actual graded top spaces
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

abbrev H (A : Stock V L) (j : ℕ) := F.Top S (D.F A K) (D.w A) j

variable (j : ℕ)

def onTop (hP : A.Natural B P) : F.H S D A j →ₗ[K] F.H S D B j :=
  Submodule.mapQ _ _ (F.gradedMap S D j hP (d+1)) (by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,F.chain S D j hP d y⟩)

theorem on_class (hP : A.Natural B P) (x : F.Term (D.w A) j K (d+1)) :
    F.onTop S D j hP (F.quotient S (D.F A K) (D.w A) j x) =
      F.quotient S (D.F B K) (D.w B) j (F.gradedMap S D j hP (d+1) x) := rfl

theorem on_id (A : Stock V L) (x : F.H S D A j) :
    F.onTop S D j (Natural.id (K := K) A) x = x := by
  obtain ⟨v,rfl⟩ := F.surj S (D.F A K) (D.w A) j x
  rw [F.on_class]
  apply congrArg
  apply F.put_inj S (D.F A K) (D.w A) j
  rw [F.realizes]
  generalize F.put S (D.F A K) (D.w A) j (d+1) v = u
  funext e
  let a := F.label (e.1.val.headD ⊤)
  have hm : matrix S D (Natural.id (K := K) A) a = 1 := by
    rw [matrix,D.choose_id]
    ext i k
    by_cases h : i = k <;> simp [Matrix.one_apply,h]
  change (matrix S D (Natural.id (K := K) A) a *ᵥ (fun i => u ⟨e.1,i⟩)) e.2 = u e
  rw [hm,Matrix.one_mulVec]

theorem on_comp (hQ : B.Natural Z Q) (hP : A.Natural B P) (x : F.H S D A j) :
    F.onTop S D j (hQ.compose hP) x = F.onTop S D j hQ (F.onTop S D j hP x) := by
  obtain ⟨v,rfl⟩ := F.surj S (D.F A K) (D.w A) j x
  rw [F.on_class,F.on_class,F.on_class]
  apply congrArg
  apply F.put_inj S (D.F Z K) (D.w Z) j
  rw [F.realizes,F.realizes,F.realizes]
  generalize F.put S (D.F A K) (D.w A) j (d+1) v = u
  funext e
  let a := F.label (e.1.val.headD ⊤)
  let t : g.Tableau A → Pol K d := fun i => u ⟨e.1,i⟩
  change (matrix S D (hQ.compose hP) a *ᵥ t) e.2 =
    (matrix S D hQ a *ᵥ (matrix S D hP a *ᵥ t)) e.2
  rw [matrix, D.choose_comp hQ hP, Matrix.map_mul, Matrix.mulVec_mulVec]
  rfl

theorem on_sum {I : Type*} [Fintype I] (p : I → Matrix B.Word A.Word K)
    (hp : ∀ t, A.Natural B (p t)) (h : P = ∑ t, p t) (hP : A.Natural B P)
    (x : F.H S D A j) :
    F.onTop S D j hP x = ∑ t, F.onTop S D j (hp t) x := by
  obtain ⟨v,rfl⟩ := F.surj S (D.F A K) (D.w A) j x
  rw [F.on_class]
  change _ = ∑ t, F.quotient S (D.F B K) (D.w B) j (F.gradedMap S D j (hp t) (d+1) v)
  rw [← map_sum]
  apply congrArg
  apply F.put_inj S (D.F B K) (D.w B) j
  rw [map_sum]
  rw [F.realizes S D j hP]
  conv_rhs =>
    arg 2
    ext t
    rw [F.realizes S D j (hp t)]
  generalize F.put S (D.F A K) (D.w A) j (d+1) v = u
  funext e
  rw [Finset.sum_apply]
  let a := F.label (e.1.val.headD ⊤)
  let t : g.Tableau A → Pol K d := fun i => u ⟨e.1,i⟩
  have hm : matrix S D hP a = ∑ i, matrix S D (hp i) a := by
    ext i k
    rw [matrix, Matrix.map_apply, D.choose_sum p hp h, Matrix.sum_apply, map_sum, Matrix.sum_apply]
    rfl
  let k : g.Tableau B := e.2
  change (matrix S D hP a *ᵥ t) k = ∑ i, (matrix S D (hp i) a *ᵥ t) k
  rw [hm, Matrix.sum_mulVec,Finset.sum_apply]

theorem on_equal {P' : Matrix B.Word A.Word K} (h : P = P') (hP : A.Natural B P)
    (hP' : A.Natural B P') : F.onTop S D j hP = F.onTop S D j hP' := by
  subst P'
  rfl

def includeH (h : F.Stronger G) (A : Stock V L) : G.H S D A j →ₗ[K] F.H S D A j :=
  F.inclusion S (D.F A K) G (D.w A) j (g.grade A D.c D.b D.ok) h

theorem intertwined (h : F.Stronger G) (hP : A.Natural B P) (x : G.H S D A j) :
    F.onTop S D j hP (F.includeH S D G j h A x) =
      F.includeH S D G j h B (G.onTop S D j hP x) := by
  obtain ⟨v,rfl⟩ := G.surj S (D.F A K) (D.w A) j x
  rw [includeH, includeH, F.inclusion_class, F.on_class, G.on_class, F.inclusion_class,
    F.natural_transfer]

end Flats

end MatroidTests

end
end CommutingLifts
