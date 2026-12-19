import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Localization.FractionRing

/-! A field of fractions has no new algebraic constants if the
base-valued evaluations separate zero in the underlying domain.
Only one evaluation, avoiding the denominator, is needed. -/
namespace MovingExceptions

open Polynomial

variable {F : Type*} [Field F] (R : Type*) [CommRing R] [IsDomain R]
    [Algebra F R] {K : Type*} [Field K] [Algebra F K] [Algebra R K]
    [IsFractionRing R K] [IsScalarTower F R K]

theorem fraction_constants
    (separate : ∀ y : R, y ≠ 0 → ∃ e : R →ₐ[F] F, e y ≠ 0)
    (a : K) (ha : IsIntegral F a) : ∃ b : F, algebraMap F K b = a := by
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective R a
  obtain ⟨e,he⟩ := separate y (nonZeroDivisors.ne_zero hy)
  let p := minpoly F a
  let q := p.map (algebraMap F R)
  let b := e x / e y
  have hr : aeval (algebraMap R K x / algebraMap R K y) q = 0 := by
    rw [hxy,aeval_map_algebraMap]
    exact minpoly.aeval F a
  have hinj := IsFractionRing.injective R K
  have hq : eval x (q.scaleRoots y) = 0 := by
    have h := scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero hinj hr hy
    rw [aeval_def,eval₂_at_apply] at h
    exact hinj (h.trans (map_zero _).symm)
  have hm : e.toRingHom y * b = e.toRingHom x := mul_div_cancel₀ _ he
  have hz : (e y) ^ q.natDegree * aeval b p = 0 := by
    have h := scaleRoots_eval₂_mul (p := q) e.toRingHom b y
    rw [hm,eval₂_at_apply e.toRingHom,hq,map_zero] at h
    unfold q at h
    have hc : e.toRingHom.comp (algebraMap F R) = algebraMap F F := e.comp_algebraMap
    rw [eval₂_map,hc,← aeval_def] at h
    exact h.symm
  have hb := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ he)
  have hp : p = X - C b := by
    unfold p
    rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha) hb (minpoly.monic ha)]
    exact minpoly.eq_X_sub_C F b
  have ha' : aeval a p = 0 := minpoly.aeval F a
  rw [hp,map_sub,aeval_X,aeval_C,sub_eq_zero] at ha'
  exact ⟨b,ha'.symm⟩

end MovingExceptions
