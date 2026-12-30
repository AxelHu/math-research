module

public import CommutingLifts.SmoothLocusCorners
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

/-!
# The commuting-triple differential

The three coordinates in (4.1) are written cyclically, using the
convention ad Y A = [A,Y]. Conjugation gives tangent directions;
left multiplication by X preserves the tangent space. The linear
Bianchi identity will control the last free matrix in Section 8.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

local notation "Trip" => (E × E × E)

variable (X Y Z : Module.End K V)

def ad : E →ₗ[K] E := LinearMap.mulRight K X - LinearMap.mulLeft K X

theorem ad_apply (A : E) : ad X A = A * X - X * A := rfl

private theorem commute_ad {X Y : E} (h : X * Y = Y * X) (A : E) :
    ad X (ad Y A) = ad Y (ad X A) := by
  simp only [ad_apply]
  calc
    _ = A * (Y * X) - Y * A * X - X * A * Y + (X * Y) * A := by noncomm_ring
    _ = A * (X * Y) - Y * A * X - X * A * Y + (Y * X) * A := by rw [h]
    _ = _ := by noncomm_ring

theorem ad_left {X Y : E} (h : X * Y = Y * X) (A : E) :
    ad Y (X * A) = X * ad Y A := by
  rw [ad_apply, ad_apply, mul_sub, mul_assoc, ← mul_assoc Y X, ← h, mul_assoc]

/-- Linearization of the three commuting equations. -/
def differential : Trip →ₗ[K] Trip where
  toFun a := (ad Z a.2.1 - ad Y a.2.2,
    ad X a.2.2 - ad Z a.1, ad Y a.1 - ad X a.2.1)
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm]; rfl
  map_smul' r a := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,← smul_sub,
    RingHom.id_apply]; rfl

def orbit : E →ₗ[K] Trip := (ad X).prod ((ad Y).prod (ad Z))

def left : Trip →ₗ[K] Trip :=
  (LinearMap.mulLeft K X).prodMap
    ((LinearMap.mulLeft K X).prodMap (LinearMap.mulLeft K X))

variable {X Y Z}

theorem orbit_tangent (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (S : E) :
    differential X Y Z (orbit X Y Z S) = 0 := by
  change (ad Z (ad Y S) - ad Y (ad Z S), ad X (ad Z S) - ad Z (ad X S),
    ad Y (ad X S) - ad X (ad Y S)) = _
  rw [commute_ad hyz,commute_ad hxz,commute_ad hxy,sub_self,sub_self,sub_self]
  rfl

theorem differential_left (hxy : X * Y = Y * X) (hxz : X * Z = Z * X) (U : Trip) :
    differential X Y Z (left X U) = left X (differential X Y Z U) := by
  change (ad Z (X * U.2.1) - ad Y (X * U.2.2),
    ad X (X * U.2.2) - ad Z (X * U.1), ad Y (X * U.1) - ad X (X * U.2.1)) =
     (X * (ad Z U.2.1 - ad Y U.2.2), X * (ad X U.2.2 - ad Z U.1),
       X * (ad Y U.1 - ad X U.2.1))
  simp only [ad_left hxy, ad_left hxz, ad_left (X := X) (Y := X) rfl, mul_sub]

theorem bianchi (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (U : Trip) :
    let b := differential X Y Z U
    ad X b.1 + ad Y b.2.1 + ad Z b.2.2 = 0 := by
  change ad X (ad Z U.2.1 - ad Y U.2.2) + ad Y (ad X U.2.2 - ad Z U.1) +
    ad Z (ad Y U.1 - ad X U.2.1) = 0
  rw [map_sub,map_sub,map_sub,commute_ad hxy,commute_ad hxz,commute_ad hyz]
  abel

end
end CommutingLifts.SmoothLocus
