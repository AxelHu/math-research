import CutOverlaps.PlaceSelectFieldFinite

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Places

theorem module_finite {R B : Type} [CommRing R] [IsDomain R] [Countable R] [CharZero R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.IsTorsionFree R B] [Module.Finite R B]
    (u : B →+* ℂ) (hu : Function.Injective u)
    (base : Narrow (Set.range (u.comp (algebraMap R B)))) :
    Narrow (Set.range u) := by
  let v : FractionRing B →+* ℂ := IsFractionRing.lift hu
  have e : v.comp (algebraMap B (FractionRing B)) = u :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap (K:=FractionRing B) hu r
  have eq : v.comp (algebraMap R (FractionRing B)) = u.comp (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R B (FractionRing B),← RingHom.comp_assoc,e]
  letI := count_fraction R (FractionRing R)
  letI : Algebra (FractionRing R) (FractionRing B) := FractionRing.liftAlgebra R _
  rw [←eq] at base
  have h := finite_field R B (FractionRing R) (FractionRing B) v base
  rwa [e] at h

end CutOverlaps.PlaceSelect.FieldTools
