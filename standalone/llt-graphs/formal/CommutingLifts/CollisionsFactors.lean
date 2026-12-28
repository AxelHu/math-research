module
public import CommutingLifts.CollisionsPairSplit

/-!
# Factoring the internal divisor and the two substitutions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)


/-- Embed a polynomial on a subset of variables into the original ring. -/
abbrev inc {U R : Type*} [CommRing R] {a : U → Prop} :=
  MvPolynomial.rename (Subtype.val : Subtype a → U) (R := R)

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem side_denominator :
    inc ((part g p).denominator K) =
      ∏ z : Pairs (Columns g p), Grid.factor K (forget z) ^
        (if g.inner (forget z) then g.base (forget z) else 0) := by
  rw [Grid.denominator,map_prod]
  apply prod_congr rfl
  intro z _
  have he : (part g p).inner z ↔ g.inner (forget z) := Subtype.ext_iff
  rw [map_pow,Grid.factor,map_sub,rename_X,rename_X,base,he]
  rfl

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem denominator :
    g.denominator K =
      inc ((part g p).denominator K) * inc ((part g (Outside p)).denominator K) := by
  rw [side_denominator,side_denominator]
  refine prod_split (fun a => p (g.diag a))
    (fun e => Grid.factor K e ^ (if g.inner e then g.base e else 0)) ?_
  intro e
  by_cases h : g.inner e
  · exact Or.inl (iff_of_eq (congrArg p h))
  · exact Or.inr (by simp [h])

omit [Fintype V] [Fintype T] [Fintype C] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem column (r : MvPolynomial (g.Region p) K) :
    g.column K (inc r) = inc ((part g p).column K r) := by
  have he : (g.column K).comp inc = inc.comp ((part g p).column K) := by
    ext i
    simp only [AlgHom.comp_apply,inc,rename_X,Grid.column_X]
    rfl
  exact AlgHom.congr_fun he r

omit [Fintype V] [Fintype T] [Fintype C] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem diagram (r : MvPolynomial (Columns g p) K) :
    g.diagram K (inc r) = inc ((part g p).diagram K r) := by
  have he : (g.diagram K).comp inc = inc.comp ((part g p).diagram K) := by
    ext i
    simp only [AlgHom.comp_apply,inc,rename_X,Grid.diagram_X]
    rfl
  exact AlgHom.congr_fun he r

end Split

end Collisions

end
end CommutingLifts
