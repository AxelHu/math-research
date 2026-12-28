module
public import CommutingLifts.CumulantsCharacteristic
public import CommutingLifts.CumulantsIntertwiner

/-!
# Faithfulness on every row before passage to polynomial coordinates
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

/-- A fixed tuple and its admissible coloring and pairwise shifts. -/
structure Setting (g : Grid V C T) (s : ℕ) where
  c : T → Clr s
  b : Pairs T → ℕ
  ok : ∀ t, b t ≤ g.minimum t


namespace Setting

variable {L M N K : Type*} [LinearOrder L] [LinearOrder M] [LinearOrder N]
    [Fintype L] [Fintype M] [Fintype N]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] (D : g.Setting s)
    (A : Stock V L) (B : Stock V M) (U : Stock V N)

abbrev R (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] := (g.actual A D.c D.b D.ok K).rows
abbrev F (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] := g.system A D.c D.b D.ok K
abbrev w := g.exponent A D.c D.b
abbrev H (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] (d : ℕ) := g.piece A D.c D.b D.ok K d

def raw (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    g.Source A K →ₛₗ[g.substitute K] (A.Word → MvPolynomial T K) where
  toFun f := g.project A f.val
  map_add' u v := by funext y; exact g.additive A u.property v.property y
  map_smul' r v := by funext y; exact g.semilinear A v.property y r

/-- All rows, including invalid ones. The action need not preserve
the subset of good rows, so we keep this larger table. -/
def whole (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (π : Part s) :
    Matrix A.Word (g.Tableau A) (MvPolynomial T K) :=
  Matrix.of fun y j =>
    g.project A (g.basisLift A K (Setoid.comap D.c π) j.val).val y

theorem span (π : Part s) {f : A.Word → MvPolynomial V K}
    (hf : A.Spl (g.graph (Setoid.comap D.c π)) f) :
    ∃ x, (D.whole A K π) *ᵥ x = g.project A f := by
  let P := g.actual A D.c D.b D.ok K
  let v : g.Source A K := ⟨f,g.forget A bot_le hf⟩
  let N := LinearMap.range (D.whole A K π).mulVecLin
  have hc : raw (g := g) A K v ∈ N := by
    refine Elimination.image P.X P.sep (P.L π) (raw (g := g) A K) N (P.G π)
      (P.inside π) (P.early π) (P.lead π) ?_ v hf
    intro y
    by_cases h : g.Valid (A.read y)
    · let j : g.Tableau A := ⟨y,h⟩
      exact ⟨Pi.single j 1, by rw [mulVecLin_apply,mulVec_single_one]; rfl⟩
    · have hz : raw (g := g) A K (P.G π y) = 0 :=
        funext ((g.basisSpec (K := K) A (Setoid.comap D.c π) y).bad h)
      rw [hz]
      exact N.zero_mem
  exact hc

theorem independent (π : Part s) : Function.Injective (D.whole A K π).mulVec := by
  intro x y he
  apply (D.R A K).independent π
  funext i
  exact congrFun he i.val

theorem cancel {J : Type*} (π : Part s) {P Q : Matrix (g.Tableau A) J (MvPolynomial T K)}
    (h : D.whole A K π * P = D.whole A K π * Q) : P = Q := by
  apply Matrix.ext
  intro i j
  have he : D.whole A K π *ᵥ (fun k => P k j) =
      D.whole A K π *ᵥ (fun k => Q k j) :=
    funext (fun y => congrFun (congrFun h y) j)
  exact congrFun (D.independent A π he) i

theorem transition (π σ : Part s) (h : σ ≤ π) :
    let R := (D.R A K).display
    D.whole A K π = R.P π σ • (D.whole A K σ * R.step π σ h) := by
  let R := (D.R A K).display
  have hx (j : g.Tableau A) : ∃ x, D.whole A K σ *ᵥ x = fun y => D.whole A K π y j :=
    D.span A σ (g.forget A (D := Setoid.comap D.c π) (B := Setoid.comap D.c σ)
      (fun _ _ e => h e) (g.basisSpec (K := K) A (Setoid.comap D.c π) j.val).spline)
  choose x hx using hx
  let X := Matrix.of fun i j => x j i
  have he : D.whole A K π = D.whole A K σ * X :=
    Matrix.ext fun i j => (congrFun (hx j) i).symm
  have ht : R.L π = R.L σ * X := Matrix.ext fun i j => congrFun (congrFun he i.val) j
  have hu : X = R.P π σ • R.step π σ h := by
    have hv := ht.symm.trans (R.spec π σ h)
    rw [← Matrix.mul_smul] at hv
    apply Matrix.ext
    intro i j
    exact congrFun ((D.R A K).independent σ (a₁ := fun k => X k j)
      (a₂ := fun k => (R.P π σ • R.step π σ h) k j)
      (funext fun u => congrFun (congrFun hv u) j)) i
  rw [he,hu,Matrix.mul_smul]

end Setting
end Grid

end Cumulants

end
end CommutingLifts
