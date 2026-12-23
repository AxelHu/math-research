import CutOverlaps.PlaceSelectFieldTrace
import CutOverlaps.PlaceSelectFieldClear

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Module Places

/-- Pass from a finite ring extension to its fraction fields. Each
trace-dual coordinate has a fixed common denominator because the
original ring is module-finite. -/
theorem finite_field (R B K L : Type) [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Module.Finite R B] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Countable K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra B L] [IsScalarTower R B L] [IsFractionRing B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (u : L →+* ℂ) (base : Narrow (Set.range (u.comp (algebraMap R L)))) :
    Narrow (Set.range (u.comp (algebraMap B L))) := by
  let b := Module.finBasis K L
  let m := (IsScalarTower.toAlgHom R B L).toLinearMap
  let t i := ((b.traceDual.coord i).restrictScalars R).comp m
  choose d nz clear_eq using fun i => clear (t i)
  choose f control read using fun i => project u b i
  let g i x := u (algebraMap K L (d i)) * f i x
  have recovers i (x : B) :
      g i (u (algebraMap B L x)) = u (algebraMap K L (d i * t i x)) := by
    have eval : t i x = b.traceDual.coord i (algebraMap B L x) := by
      dsimp only [t,m,LinearMap.comp_apply,LinearMap.restrictScalars_apply,AlgHom.toLinearMap_apply]
      rfl
    simp only [g,read,map_mul,eval]
  refine recover (k:=g) (fun i => (control i).scale _) (fun i => below base ?_) ?_
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨r,e⟩ := clear_eq i x
    refine ⟨r,?_⟩
    rw [RingHom.comp_apply,RingHom.comp_apply,recovers,IsScalarTower.algebraMap_apply R K L,e]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
  apply congrArg u
  apply b.traceDual.repr.injective
  ext i
  have same := eq i
  rw [RingHom.comp_apply,RingHom.comp_apply,recovers,recovers] at same
  have eq' := mul_left_cancel₀ (nz i) ((algebraMap K L).injective (u.injective same))
  dsimp only [t,m,LinearMap.comp_apply,LinearMap.restrictScalars_apply,AlgHom.toLinearMap_apply] at eq'
  exact eq'

end CutOverlaps.PlaceSelect.FieldTools
