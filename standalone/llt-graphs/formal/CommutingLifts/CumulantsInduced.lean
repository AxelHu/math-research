module
public import CommutingLifts.CumulantsWhole
public import CommutingLifts.CumulantsTransfer

/-!
# Natural graded matrices before the color substitution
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

theorem induced (hP : A.Natural B P) (π : Part s) :
    ∃ Z : Matrix (g.Tableau B) (g.Tableau A) (MvPolynomial T K),
      D.whole B K π * Z = P.map MvPolynomial.C * D.whole A K π := by
  let E := Setoid.comap D.c π
  have aux (j : g.Tableau A) :
      ∃ z, D.whole B K π *ᵥ z =
        P.map MvPolynomial.C *ᵥ (fun y => D.whole A K π y j) := by
    let f := (g.basisLift A K E j.val).val
    have hf : A.Spl (g.graph E) f := (g.basisSpec A E j.val).spline
    obtain ⟨z,hz⟩ := D.span B π (hP.spline hf)
    exact ⟨z,hz.trans (g.move_project hP (g.forget A bot_le hf))⟩
  choose z hz using aux
  exact ⟨Matrix.of fun i j => z j i, Matrix.ext fun i j => congrFun (hz j) i⟩

def matrix (hP : A.Natural B P) (π : Part s) := (D.induced hP π).choose

theorem formula (hP : A.Natural B P) (π : Part s) :
    D.whole B K π * D.matrix hP π = P.map MvPolynomial.C * D.whole A K π :=
  (D.induced hP π).choose_spec

theorem homogeneous (hP : A.Natural B P) (π : Part s) (i : g.Tableau B) (j : g.Tableau A) :
    slice (D.w B π i) (D.w A π j) (D.matrix hP π i j) = D.matrix hP π i j := by
  let E := (g.tableData B D.c D.b D.ok).edges K
  have hg : Degree.Graded (E.mass π E.shift) (D.w B π) (D.whole B K π) :=
    fun y z => g.full_degree B D.c D.b D.ok π z y
  refine coordinates hg (D.independent _ _) (n := D.w A π j)
    (x := fun i => D.matrix hP π i j) ?_ i
  intro y
  change ((D.whole B K π * D.matrix hP π) y j).IsHomogeneous _
  rw [D.formula, Matrix.mul_apply]
  apply IsHomogeneous.sum
  intro x _
  exact (g.full_degree (K := K) A D.c D.b D.ok π j x).C_mul (P y x)

theorem commutes (hP : A.Natural B P) (π σ : Part s) (h : σ ≤ π) :
    (D.R B K).display.step π σ h * D.matrix hP π =
      D.matrix hP σ * (D.R A K).display.step π σ h := by
  let p := (D.R B K).display.P π σ
  have hn : p ≠ 0 := (D.R B K).display.nonvanish π σ h
  have ht := D.formula hP π
  rw [D.transition B π σ h,D.transition A π σ h,Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (P.map MvPolynomial.C),
    ← D.formula hP σ, Matrix.mul_assoc] at ht
  apply D.cancel B σ
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ hn (congrFun (congrFun ht i) j)

theorem matrix_id (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (π : Part s) :
    D.matrix (Natural.id (K := K) A) π = 1 := by
  apply D.cancel A π
  rw [D.formula,Matrix.mul_one]
  have he : (1 : Matrix A.Word A.Word K).map (MvPolynomial.C (σ := T)) = 1 :=
    map_one MvPolynomial.C.mapMatrix
  rw [he,Matrix.one_mul]

theorem matrix_comp (hQ : B.Natural U Q) (hP : A.Natural B P) (π : Part s) :
    D.matrix (hQ.compose hP) π = D.matrix hQ π * D.matrix hP π := by
  apply D.cancel U π
  rw [D.formula,← Matrix.mul_assoc,D.formula,Matrix.mul_assoc,D.formula,
    ← Matrix.mul_assoc]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum,map_mul]

end Setting
end Grid

end Cumulants

end
end CommutingLifts
