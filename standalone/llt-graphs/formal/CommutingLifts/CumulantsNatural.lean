module
public import CommutingLifts.CumulantsInduced

/-!
# Functoriality and additivity after color specialization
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

def identify (K : Type*) [CommRing K] : MvPolynomial T K →ₐ[K] Pol K s :=
  aeval fun t => color (D.c t)

def choose (hP : A.Natural B P) (π : Part s) :
    Matrix (g.Tableau B) (g.Tableau A) (Pol K s) :=
  (D.matrix hP π).map (D.identify K)

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem map_prod {I J H : Type*} [Fintype J]
    (X : Matrix I J (MvPolynomial T K)) (Y : Matrix J H (MvPolynomial T K)) :
    (X * Y).map (D.identify K) = X.map (D.identify K) * Y.map (D.identify K) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum,map_mul]

theorem choose_comp (hQ : B.Natural U Q) (hP : A.Natural B P) (π : Part s) :
    D.choose (hQ.compose hP) π = D.choose hQ π * D.choose hP π := by
  rw [choose, D.matrix_comp, D.map_prod]
  rfl

theorem choose_id (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (π : Part s) :
    D.choose (Natural.id (K := K) A) π = 1 := by
  rw [choose, D.matrix_id]
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem choose_commutes (hP : A.Natural B P) (π σ : Part s) (h : σ ≤ π) :
    (D.F B K).T π σ h * D.choose hP π = D.choose hP σ * (D.F A K).T π σ h := by
  have he := congrArg (fun M => M.map (D.identify K)) (D.commutes hP π σ h)
  rw [D.map_prod,D.map_prod] at he
  exact he

theorem choose_degree (hP : A.Natural B P) (π : Part s)
    (i : g.Tableau B) (j : g.Tableau A) :
    slice (D.w B π i) (D.w A π j) (D.choose hP π i j) = D.choose hP π i j := by
  let Y : T → Pol K s := fun t => color (D.c t)
  have hy (t) : (Y t).IsHomogeneous 1 := by
    unfold Y
    cases D.c t
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  rw [choose,Matrix.map_apply,identify,← Degree.specialize Y hy,D.homogeneous]

theorem matrix_sum {I : Type*} [Fintype I] (p : I → Matrix B.Word A.Word K)
    (hp : ∀ t, A.Natural B (p t)) (h : P = ∑ t, p t) (hP : A.Natural B P) (π : Part s) :
    D.matrix hP π = ∑ t, D.matrix (hp t) π := by
  apply D.cancel B π
  rw [D.formula,Matrix.mul_sum]
  simp_rw [D.formula]
  rw [← Matrix.sum_mul]
  congr 1
  apply Matrix.ext
  intro i j
  rw [h,Matrix.map_apply,Matrix.sum_apply,map_sum,Matrix.sum_apply]
  rfl

theorem choose_sum {I : Type*} [Fintype I] (p : I → Matrix B.Word A.Word K)
    (hp : ∀ t, A.Natural B (p t)) (h : P = ∑ t, p t) (hP : A.Natural B P) (π : Part s) :
    D.choose hP π = ∑ t, D.choose (hp t) π := by
  rw [choose,D.matrix_sum p hp h]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,Matrix.sum_apply,map_sum,Matrix.sum_apply]
  rfl

end Setting
end Grid

end Cumulants

end
end CommutingLifts
