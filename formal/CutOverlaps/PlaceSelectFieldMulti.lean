import CutOverlaps.PlaceSelectFieldPolynomial
import Mathlib.RingTheory.NoetherNormalization

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open MvPolynomial Places

variable {R : Type} [CommRing R] [IsDomain R] [Countable R]

theorem count_mv (R : Type) [CommRing R] [Countable R] (n : ℕ) :
    Countable (MvPolynomial (Fin n) R) :=
  (AddMonoidAlgebra.coeff_injective (R:=R) (M:=Fin n →₀ ℕ)).countable

theorem multivariate (n : ℕ) (u : MvPolynomial (Fin n) R →+* ℂ)
    (hu : Function.Injective u) (base : Narrow (Set.range (u.comp C))) :
    Narrow (Set.range u) := by
  induction n with
  | zero =>
    apply below base
    rintro _ ⟨p,rfl⟩
    exact ⟨coeff 0 p,congrArg u (eq_C_of_isEmpty p).symm⟩
  | succ n ih =>
    letI := count_mv R n
    let e := finSuccEquiv R n
    let h := u.comp e.symm.toRingEquiv.toRingHom
    have inj : Function.Injective h := hu.comp e.symm.injective
    have d : Narrow (Set.range (h.comp Polynomial.C)) := by
      apply ih _ (inj.comp Polynomial.C_injective)
      apply below base
      rintro _ ⟨x,rfl⟩
      refine ⟨x,?_⟩
      change u (C x) = u (e.symm (Polynomial.C (C x)))
      exact congrArg u (e.symm.commutes x).symm
    apply below (polynomial h inj d)
    rintro _ ⟨p,rfl⟩
    exact ⟨e p,congrArg u (e.symm_apply_apply p)⟩

end CutOverlaps.PlaceSelect.FieldTools
