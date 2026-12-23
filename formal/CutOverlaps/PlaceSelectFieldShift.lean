import CutOverlaps.PlaceSelectFieldInfinity
import CutOverlaps.PlaceSelectFieldRecover
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Polynomial

variable {R : Type} [CommRing R] [IsDomain R] [Countable R]

omit [IsDomain R] [Countable R] in
theorem evaluate (u : R[X] →+* ℂ) (p : R[X]) :
    (p.map (u.comp C)).eval (u X) = u p := by
  rw [eval_map]
  have eq : eval₂RingHom (u.comp C) (u X) = u := by
    ext <;> simp
  exact DFunLike.congr_fun eq p

/-- The transcendental variable may be shifted by an arbitrary integer,
leaving the original coefficient subring fixed. -/
theorem shifted (u : R[X] →+* ℂ) (hu : Function.Injective u) (n : ℕ) :
    ∃ σ : ℂ →+* ℂ, ∀ p : R[X], σ (u p) = (p.map (u.comp C)).eval (u X + n) := by
  letI := count_poly R
  let v := u.comp (taylorAlgHom (n:R)).toRingHom
  have iv : Function.Injective v := hu.comp (taylor_injective (n:R))
  obtain ⟨σ,e⟩ := extend Cardinal.mk_complex.ge u v hu iv
  refine ⟨σ,?_⟩
  intro p
  rw [e]
  change u (taylor (n:R) p) = _
  rw [← evaluate u (taylor _ p),map_taylor,taylor_eval,map_natCast]

end CutOverlaps.PlaceSelect.FieldTools
