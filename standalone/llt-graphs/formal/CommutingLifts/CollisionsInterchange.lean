module
public import CommutingLifts.CollisionsBasis

/-!
# An inclusion over distinct variables gives a homogeneous natural map on colored coordinates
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


def Moves (P : Matrix (Std W) (Std V) K) (π : Part s) :=
  Sends (separate D) (separate E) P (spread D π) (spread E π)


variable {D E} {P : Matrix (Std W) (Std V) K} {π σ : Part s}


namespace Moves

theorem factor (hp : Moves D E P π) :
    ∃ B, basis E K π * B = P.map MvPolynomial.C * basis D K π :=
  Carries.factor hp

def chart (hp : Moves D E P π) := hp.factor.choose

theorem square (hp : Moves D E P π) :
    basis E K π * hp.chart = P.map MvPolynomial.C * basis D K π := hp.factor.choose_spec

theorem degree (hp : Moves D E P π) (j : Tab h) (i : Tab g) :
    Degree.slice (deg E π j) (deg D π i) (hp.chart j i) = hp.chart j i :=
  Carries.degree_map P _ _ _ _ hp.square (basis_degree D π) (basis_degree E π)
    (basis_inj E π) j i

theorem natural (hp : Moves D E P π) (hq : Moves D E P σ) (h : σ ≤ π) :
    leg E K π σ h * hp.chart = hq.chart * leg D K π σ h := by
  apply basis_cancel E σ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,basis_step,hp.square,hq.square,
    Matrix.mul_assoc,basis_step]

theorem undo {Q : Matrix (Std V) (Std W) K} (hp : Moves D E P π)
    (hq : Moves E D Q π) (he : P * Q = 1) : hp.chart * hq.chart = 1 := by
  apply basis_cancel E π
  rw [← Matrix.mul_assoc,hp.square,Matrix.mul_assoc,hq.square,← Matrix.mul_assoc,
    ← Matrix.map_mul,he,Matrix.map_one,Matrix.one_mul,Matrix.mul_one]
  · exact map_zero _
  · exact map_one _

theorem intertwine (hp : Moves D E P π) (e : V ≃ W)
    (he : P.mulVecLin ∈ Virtual.hom (representation V K) (Types.change e (representation W K)))
    (τ : Perm V) :
    hp.chart * D.matrix (act_nat K τ) π =
      E.matrix (act_nat K (e.permCongr τ)) π * hp.chart := by
  have ht : P * action K τ = action K (e.permCongr τ) * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact he τ (Pi.single i 1)
  apply basis_cancel E π
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.square,basis_action,Matrix.mul_assoc,
    Matrix.mul_assoc,basis_action,hp.square,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.map_mul,← Matrix.map_mul,ht]

def specialized (hp : Moves D E P π) := hp.chart.map (D.identify K)

theorem specialize_degree (hp : Moves D E P π) (j : Tab h) (i : Tab g) :
    Degree.slice (deg E π j) (deg D π i) (hp.specialized j i) = hp.specialized j i := by
  let Y : T → Coordinate.Pol K s := fun t => Coordinate.color (D.c t)
  have hy (t) : (Y t).IsHomogeneous 1 := by
    unfold Y
    cases D.c t
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · exact MvPolynomial.isHomogeneous_X _ _
  rw [specialized,Matrix.map_apply,Grid.Setting.identify,← Degree.specialize Y hy,hp.degree]

end Moves
end Motion

end Collisions

end
end CommutingLifts
