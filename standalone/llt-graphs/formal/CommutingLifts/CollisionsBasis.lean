module
public import CommutingLifts.CollisionsSpread

/-!
# Normalized colored frames over distinct coordinates and their actual transitions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


open Bridge
variable {s : ℕ} (D : g.Setting s) (E : h.Setting s)


abbrev Tab (g : Grid V C T) := g.Tableau (standard V)
abbrev deg := D.w (standard V)
abbrev leg (K : Type*) [Field K] (π σ : Part s) (h : σ ≤ π) :=
  (D.R (standard V) K).display.step π σ h

def basis (K : Type*) [Field K] (π : Part s) :=
  frame (separate D) (standard V) K (spread D π)

theorem basis_inj (π : Part s) : Function.Injective (basis D K π).mulVec :=
  faithful _ _ (separate_inj D) _

theorem basis_cancel {I : Type*} (π : Part s)
    {P Q : Matrix (Tab g) I (MvPolynomial T K)} (he : basis D K π * P = basis D K π * Q) :
    P = Q := by
  apply Matrix.ext
  intro i j
  exact congrFun (basis_inj D π (a₁ := P.col j) (a₂ := Q.col j)
    (funext fun u => congrFun (congrFun he u) j)) i

theorem basis_degree (π : Part s) :
    Degree.Graded 0 (deg D π) (basis D K π) := by
  rw [deg,← spread_weight D (standard V) π]
  exact homogeneous _ _ (separate_inj D) _

theorem basis_step (π σ : Part s) (h : σ ≤ π) :
    basis D K σ * leg D K π σ h = basis D K π := by
  rw [leg,← spread_step D (standard V) π σ h,basis,basis,frame,frame,
    Matrix.mul_assoc,entry,entry,((separate D).R (standard V) K).display.composition]

theorem basis_action {P : Matrix (Std V) (Std V) K}
    (hP : (standard V).Natural (standard V) P) (π : Part s) :
    basis D K π * D.matrix hP π = P.map MvPolynomial.C * basis D K π := by
  have he : (separate D).matrix hP (spread D π) = D.matrix hP π := by
    apply D.cancel (standard V) π
    rw [← spread_whole D _ π,(separate D).formula hP,spread_whole,D.formula]
  rw [← he]
  exact frame_action _ (separate_inj D) hP _

theorem leg_color (π σ : Part s) (h : σ ≤ π) :
    (leg D K π σ h).map (D.identify K) = (D.F (standard V) K).T π σ h := rfl

end Motion

end Collisions

end
end CommutingLifts
