module
public import CommutingLifts.CollisionsLabelSend

/-!
# Composition of the homogeneous chart matrices with the intervening change of variables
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

omit [LinearOrder I] in
theorem rename_degree (A B : Labelled I) (K : Type*) [Field K] (c : I → Clr s) (π : Part s) :
    Degree.Graded 0 (deg (A.setting c) π)
      ((basis (A.setting c) K π).map (rename (A.relabel B))) := by
  intro w j
  rw [Matrix.map_apply,rename_eq_aeval]
  have h := (basis_degree (A.setting c) (K := K) π w j).aeval
    (X (R := K) ∘ A.relabel B) (n := 1) (fun _ => isHomogeneous_X _ _)
  rwa [one_mul] at h

section
variable {U W : Type*}

omit [LinearOrder I] in
theorem twice (A B D : Labelled I) (M : Matrix U W (MvPolynomial A.T K)) :
    (M.map (rename (A.relabel B))).map (rename (B.relabel D)) =
      M.map (rename (A.relabel D)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,rename_rename,show B.relabel D ∘ A.relabel B = A.relabel D
    from funext (A.trans_relabel B D)]

omit [LinearOrder I] in
theorem named_color (A B : Labelled I) (c : I → Clr s) (M : Matrix U W (MvPolynomial A.T K)) :
    (M.map (rename (A.relabel B))).map ((B.setting c).identify K) =
      M.map ((A.setting c).identify K) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Grid.Setting.identify,aeval_rename]
  have he : ((fun i => Coordinate.color ((B.setting c).c i) : B.T → Coordinate.Pol K s) ∘
      A.relabel B) = fun i => Coordinate.color ((A.setting c).c i) := by
    funext t
    simp [setting,relabel]
  rw [he]

omit [LinearOrder I] in
theorem rename_constant (A B : Labelled I) (P : Matrix W U K) :
    (P.map MvPolynomial.C).map (rename (A.relabel B)) = P.map MvPolynomial.C :=
  Matrix.ext fun _ _ => rename_C _ _

end

namespace CarriesAt

def chart (hp : CarriesAt A B P c π) := hp.factor.choose

theorem square (hp : CarriesAt A B P c π) :
    basis (B.setting c) K π * hp.chart =
      P.map MvPolynomial.C * (basis (A.setting c) K π).map (rename (A.relabel B)) :=
  hp.factor.choose_spec

theorem degree (hp : CarriesAt A B P c π) (j : Tab B.grid) (i : Tab A.grid) :
    Degree.slice (deg (B.setting c) π j) (deg (A.setting c) π i) (hp.chart j i) = hp.chart j i :=
  Carries.degree_map P _ _ _ _ hp.square (rename_degree A B K c π)
    (basis_degree (B.setting c) π) (basis_inj (B.setting c) π) j i

theorem comp (hq : CarriesAt B D Q c π) (hp : CarriesAt A B P c π) :
    CarriesAt A D (Q * P) c π :=
  ⟨hq.ground.comp hp.ground,fun d h j => (hq.cuts d h j).comp (hp.cuts d h j)⟩

theorem chart_comp (hq : CarriesAt B D Q c π) (hp : CarriesAt A B P c π) :
    (hq.comp hp).chart = hq.chart * hp.chart.map (rename (B.relabel D)) := by
  apply basis_cancel (D.setting c) π
  rw [(hq.comp hp).square,← Matrix.mul_assoc,hq.square,Matrix.mul_assoc,
    ← Matrix.map_mul,hp.square,Matrix.map_mul,Matrix.map_mul,rename_constant,twice,
    Matrix.mul_assoc]

theorem ident (A : Labelled I) (K : Type*) [Field K] (c : I → Clr s) (π : Part s) :
    CarriesAt A A (1 : Matrix (Std A.V) (Std A.V) K) c π :=
  ⟨Carries.id _,fun _ _ _ => Carries.id _⟩

theorem chart_id (hp : CarriesAt A A (1 : Matrix (Std A.V) (Std A.V) K) c π) :
    hp.chart = 1 := by
  apply basis_cancel (A.setting c) π
  rw [hp.square,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,show ⇑(A.relabel A) = id by ext; simp [relabel],rename_id]
  rfl

end CarriesAt
end Labelled

end Collisions

end
end CommutingLifts
