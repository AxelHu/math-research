module
public import CommutingLifts.CumulantsCochainMap

/-!
# Composition and sums on the finite graded cokernel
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

variable (d : ℕ)

/-- Descent to the actual quotient by the penultimate boundary. -/
def onTop (hP : A.Natural B P) : D.H A K d →ₗ[K] D.H B K d :=
  Submodule.mapQ _ _ (D.gradedMap d hP (s+1)) (by
    rintro x ⟨y,rfl⟩
    exact ⟨_,D.chain d hP s y⟩)

def quotient (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    System.Term (D.w A) d K (s+1) →ₗ[K] D.H A K d :=
  (LinearMap.range ((D.F A K).diff (D.w A) d s)).mkQ

theorem surj (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    Function.Surjective (D.quotient d A K) := Submodule.mkQ_surjective _

theorem on_class (hP : A.Natural B P) (x : System.Term (D.w A) d K (s+1)) :
    D.onTop d hP (D.quotient d A K x) =
      D.quotient d B K (D.gradedMap d hP (s+1) x) := rfl

theorem on_id (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] (x : D.H A K d) :
    D.onTop d (Natural.id (K := K) A) x = x := by
  obtain ⟨v,rfl⟩ := D.surj d A K x
  rw [D.on_class]
  apply congrArg
  apply (D.F A K).push_inj (D.w A) d _
  rw [D.realizes]
  generalize (D.F A K).push (D.w A) d (s+1) v = u
  funext e
  change (D.choose (Natural.id (K := K) A) (e.1.val.headD ⊤) *ᵥ
    (fun i => u ⟨e.1,i⟩)) e.2 = u e
  rw [D.choose_id,Matrix.one_mulVec]

theorem on_comp (hQ : B.Natural U Q) (hP : A.Natural B P) (x : D.H A K d) :
    D.onTop d (hQ.compose hP) x = D.onTop d hQ (D.onTop d hP x) := by
  obtain ⟨v,rfl⟩ := D.surj d A K x
  rw [D.on_class,D.on_class,D.on_class]
  apply congrArg
  apply (D.F U K).push_inj (D.w U) d _
  rw [D.realizes,D.realizes,D.realizes]
  generalize (D.F A K).push (D.w A) d (s+1) v = u
  funext e
  let π := e.1.val.headD ⊤
  let t : g.Tableau A → Pol K s := fun i => u ⟨e.1,i⟩
  change (D.choose (hQ.compose hP) π *ᵥ t) e.2 =
    (D.choose hQ π *ᵥ (D.choose hP π *ᵥ t)) e.2
  rw [D.choose_comp hQ hP,Matrix.mulVec_mulVec]

theorem on_sum {I : Type*} [Fintype I] (p : I → Matrix B.Word A.Word K)
    (hp : ∀ t, A.Natural B (p t)) (h : P = ∑ t, p t) (hP : A.Natural B P)
    (x : D.H A K d) :
    D.onTop d hP x = ∑ t, D.onTop d (hp t) x := by
  obtain ⟨v,rfl⟩ := D.surj d A K x
  simp_rw [D.on_class]
  rw [← map_sum]
  apply congrArg
  apply (D.F B K).push_inj (D.w B) d _
  rw [map_sum]
  simp_rw [D.realizes]
  generalize (D.F A K).push (D.w A) d (s+1) v = u
  funext e
  rw [Finset.sum_apply]
  let π := e.1.val.headD ⊤
  let t : g.Tableau A → Pol K s := fun i => u ⟨e.1,i⟩
  let j : g.Tableau B := e.2
  change (D.choose hP π *ᵥ t) j = ∑ i, (D.choose (hp i) π *ᵥ t) j
  rw [D.choose_sum p hp h, Matrix.sum_mulVec,Finset.sum_apply]

theorem on_equal {P' : Matrix B.Word A.Word K} (h : P = P') (hP : A.Natural B P)
    (hP' : A.Natural B P') : D.onTop d hP = D.onTop d hP' := by subst P'; rfl

end Setting
end Grid

end Cumulants

end
end CommutingLifts
