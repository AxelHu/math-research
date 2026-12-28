module
public import CommutingLifts.CollisionsLevels

/-!
# Actual leading rows remain nonsingular at regular parameters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


theorem frame_lower (π : Part s) (i j : g.Tableau A) (h : i < j) :
    frame D A K π i.val j = 0 :=
  Matrix.BlockTriangular.mul ((D.R A K).lower ⊥)
    ((D.R A K).display.triangular π ⊥ bot_le) h

theorem frame_diag (hc : Function.Injective D.c) (π : Part s) (i : g.Tableau A) :
    frame D A K π i.val i = D.whole A K ⊥ i.val i * product D K π (power D A i) := by
  rw [← entry_diag D A hc]
  exact congrFun (Matrix.IsLowerTriangular.diag_mul ((D.R A K).lower ⊥)
    ((D.R A K).display.triangular π ⊥ bot_le)) i

theorem scalar_lower (π : Part s) (u : T → K) (i j : g.Tableau A) (h : i < j) :
    scalar D A u π i.val j = 0 := by
  rw [scalar,Matrix.map_apply,frame_lower D A π i j h,map_zero]

theorem scalar_diag (hc : Function.Injective D.c) {π : Part s} {u : T → K} (hu : RegularAt D u π)
    (i : g.Tableau A) : scalar D A u π i.val i ≠ 0 := by
  rw [scalar,Matrix.map_apply,frame_diag D A hc,map_mul]
  apply mul_ne_zero
  · have hh : D.whole A K ⊥ i.val i ≠ 0 := (D.R A K).display.nonzero ⊥ i
    rw [constant (bot_homogeneous D A hc i.val i),eval_C]
    intro h
    apply hh
    rw [constant (bot_homogeneous D A hc i.val i),h,map_zero]
  · rw [product,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    rw [map_pow,delta,map_sub,eval_X,eval_X]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hu _ e.property))

end Bridge

end Collisions

end
end CommutingLifts
