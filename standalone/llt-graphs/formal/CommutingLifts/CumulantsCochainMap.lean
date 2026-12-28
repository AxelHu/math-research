module
public import CommutingLifts.CumulantsNatural

/-!
# The specialized action restricts to each finite term and commutes with the differential
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open Equiv Matrix MvPolynomial ColorTable Restrictions PairTable Elimination Degree Coordinate
open scoped Classical

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ}

namespace Setting

variable {L M N K : Type*} [LinearOrder L] [LinearOrder M] [LinearOrder N]
    [Fintype L] [Fintype M] [Fintype N]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] (D : g.Setting s)
    {A : Stock V L} {B : Stock V M} {U : Stock V N}

open Stock
variable {P : Matrix B.Word A.Word K} {Q : Matrix U.Word B.Word K}

def functor (hP : A.Natural B P) (π : Part s) :
    (g.Tableau A → Pol K s) →+ (g.Tableau B → Pol K s) :=
  (D.choose hP π).mulVecLin.toAddMonoidHom

theorem compatible (hP : A.Natural B P) :
    (D.F A K).Compatible (D.F B K) (D.functor hP) := by
  intro π x
  change _ *ᵥ (D.choose hP π *ᵥ x) = D.choose hP ⊥ *ᵥ _
  rw [mulVec_mulVec, mulVec_mulVec,D.choose_commutes]

def cochain (hP : A.Natural B P) (n : ℕ) :
    (D.F A K).diagram.Vec n →ₗ[K] (D.F B K).diagram.Vec n where
  toFun := (D.F A K).applyAt (D.F B K) (D.functor hP)
  map_add' v u := by
    funext e
    let π := e.1.val.headD ⊤
    exact congrFun (map_add (D.functor hP π) (fun i => v ⟨e.1,i⟩) (fun i => u ⟨e.1,i⟩)) e.2
  map_smul' r v := by
    funext e
    let π := e.1.val.headD ⊤
    exact congrFun (map_smul ((D.choose hP π).mulVecLin.restrictScalars K) r
      (fun i => v ⟨e.1,i⟩)) e.2

variable (d : ℕ)

def gradedMap (hP : A.Natural B P) (n : ℕ) :
    System.Term (D.w A) d K n →ₗ[K] System.Term (D.w B) d K n :=
  ((D.F B K).pull (D.w B) d n).comp
    ((D.cochain hP n).comp ((D.F A K).push (D.w A) d n))

theorem comm_project (hP : A.Natural B P) (n : ℕ) (x : (D.F A K).diagram.Vec n) :
    (D.F B K).applyAt (D.F B K) (System.part (D.w B) d) (D.cochain hP n x) =
      D.cochain hP n ((D.F A K).applyAt (D.F A K) (System.part (D.w A) d) x) := by
  funext e
  exact Degree.preserve (D.choose_degree hP (e.1.val.headD ⊤)) d
    (fun i => x ⟨e.1,i⟩) e.2

theorem realizes (hP : A.Natural B P) (n : ℕ) (x : System.Term (D.w A) d K n) :
    (D.F B K).push (D.w B) d n (D.gradedMap d hP n x) =
      D.cochain hP n ((D.F A K).push (D.w A) d n x) := by
  rw [gradedMap,LinearMap.comp_apply,LinearMap.comp_apply,System.pushed,
    D.comm_project,← System.pushed,System.recover]

theorem chain (hP : A.Natural B P) (n : ℕ) (x : System.Term (D.w A) d K n) :
    (D.F B K).diff (D.w B) d n (D.gradedMap d hP n x) =
      D.gradedMap d hP (n+1) ((D.F A K).diff (D.w A) d n x) := by
  have ha : (D.F A K).Graded (D.w A) := g.grade A D.c D.b D.ok
  have hb : (D.F B K).Graded (D.w B) := g.grade B D.c D.b D.ok
  apply (D.F B K).push_inj (D.w B) d _
  rw [← System.lifts _ _ _ hb,D.realizes,D.realizes,← System.lifts _ _ _ ha]
  exact System.chain_map _ _ (D.compatible hP) _

end Setting
end Grid

end Cumulants

end
end CommutingLifts
