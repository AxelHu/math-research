module
public import CommutingLifts.CollisionsAct
public import CommutingLifts.CumulantsInduced

/-!
# Simultaneous naturality for relabelings, content projections and Young subgroups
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
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


variable {A} {M : Type*} [Fintype M] [LinearOrder M] {B : Stock V M} {P : Matrix B.Word A.Word K}

theorem frame_action (hc : Function.Injective D.c) (hP : A.Natural B P) (π : Part s) :
    frame D B K π * D.matrix hP π = P.map MvPolynomial.C * frame D A K π := by
  have h := D.formula hP π
  rw [scale_frame D B hc,scale_frame D A hc,Matrix.smul_mul,Matrix.mul_smul] at h
  exact (smul_right_injective _ (scale_ne D π)) h

theorem natural (hc : Function.Injective D.c) (hP : A.Natural B P) (π : Part s) :
    Carries (P.map MvPolynomial.C) (space D A K π) (space D B K π) :=
  Carries.of_factor (frame_action D hc hP π)

theorem natural_levels (hc : Function.Injective D.c) (hP : A.Natural B P)
    (π : Part s) (u : T → K) (n : ℕ) :
    Carries P (levels D A u π n) (levels D B u π n) :=
  Carries.filtered P (frame D A K π) (frame D B K π) (D.w A π) (D.w B π)
    (natural D hc hP π) (homogeneous _ _ hc _) (homogeneous _ _ hc _)
    (faithful _ _ hc _) u n

theorem natural_flag (hc : Function.Injective D.c) (hP : A.Natural B P)
    (e : Edge T) (n : ℕ) : Carries P (flag D A K e n) (flag D B K e n) :=
  natural_levels D hc hP _ _ _

end Bridge

end Collisions

end
end CommutingLifts
