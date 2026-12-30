module
public import CommutingLifts.CollisionsLabelChart

/-!
# Specialization commutes with composition, restrictions, and the group action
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
namespace CarriesAt

def spec (hp : CarriesAt A B P c π) := hp.chart.map ((B.setting c).identify K)

theorem spec_comp (hq : CarriesAt B D Q c π) (hp : CarriesAt A B P c π) :
    (hq.comp hp).spec = hq.spec * hp.spec := by
  rw [spec,chart_comp,Matrix.map_mul,named_color]
  rfl

theorem spec_congr {R : Matrix (Std B.V) (Std A.V) K}
    (hp : CarriesAt A B P c π) (hr : CarriesAt A B R c π) (he : P = R) :
    hp.spec = hr.spec := by subst R; rfl

theorem spec_undo {R : Matrix (Std A.V) (Std B.V) K}
    (hp : CarriesAt A B P c π) (hr : CarriesAt B A R c π) (he : P * R = 1) :
    hp.spec * hr.spec = 1 := by
  rw [← spec_comp,spec_congr _ (ident B K c π) he,spec,chart_id,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem spec_degree (hp : CarriesAt A B P c π) (j : Tab B.grid) (i : Tab A.grid) :
    Degree.slice (deg (B.setting c) π j) (deg (A.setting c) π i) (hp.spec j i) = hp.spec j i := by
  let Y : B.T → Coordinate.Pol K s := fun t => Coordinate.color ((B.setting c).c t)
  have hy (t) : (Y t).IsHomogeneous 1 := by
    unfold Y
    cases (B.setting c).c t
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  rw [spec,Matrix.map_apply,Grid.Setting.identify,← Degree.specialize Y hy,hp.degree]

theorem natural (hp : CarriesAt A B P c π) (hq : CarriesAt A B P c σ) (h : σ ≤ π) :
    leg (B.setting c) K π σ h * hp.chart =
      hq.chart * (leg (A.setting c) K π σ h).map (rename (A.relabel B)) := by
  apply basis_cancel (B.setting c) σ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,basis_step,hp.square,hq.square,
    Matrix.mul_assoc,← Matrix.map_mul,basis_step]

theorem spec_natural (hp : CarriesAt A B P c π) (hq : CarriesAt A B P c σ) (h : σ ≤ π) :
    ((B.setting c).F (standard B.V) K).T π σ h * hp.spec =
      hq.spec * ((A.setting c).F (standard A.V) K).T π σ h := by
  have he := congrArg (fun M => M.map ((B.setting c).identify K)) (hp.natural hq h)
  rw [Matrix.map_mul,Matrix.map_mul,named_color,leg_color,leg_color] at he
  exact he

theorem intertwine (hp : CarriesAt A B P c π) (a : Perm A.V) (b : Perm B.V)
    (he : P * action K a = action K b * P) :
    hp.chart * ((A.setting c).matrix (act_nat K a) π).map (rename (A.relabel B)) =
      (B.setting c).matrix (act_nat K b) π * hp.chart := by
  apply basis_cancel (B.setting c) π
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.square,basis_action,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.map_mul,basis_action,Matrix.map_mul,rename_constant,hp.square,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.map_mul,← Matrix.map_mul,he]

theorem spec_action (hp : CarriesAt A B P c π) (a : Perm A.V) (b : Perm B.V)
    (he : P * action K a = action K b * P) :
    hp.spec * (A.setting c).choose (act_nat K a) π =
      (B.setting c).choose (act_nat K b) π * hp.spec := by
  have ht := congrArg (fun M => M.map ((B.setting c).identify K)) (hp.intertwine a b he)
  rw [Matrix.map_mul,Matrix.map_mul,named_color] at ht
  exact ht

end CarriesAt
end Labelled

end Collisions

end
end CommutingLifts
