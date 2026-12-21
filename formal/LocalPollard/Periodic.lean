import LocalPollard.PeriodicBox
import LocalPollard.PeriodicLift

/-! Attainment of the limiting Pollard cost on every reciprocal mesh. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

namespace Arc

variable {P Q T : ℝ → ℝ} {n : ℕ}

private theorem onUnit_integral (P : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (∫ x, onUnit P n x * f x) = ∫ x in (0 : ℝ)..1, P (n*x) * f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [onUnit, Set.indicator, hx]

private theorem repeated_row (hq : Profile Q) (ht : Profile T)
    (fq : Function.Periodic Q 1) (ft : Function.Periodic T 1)
    (hn : 0 < (n : ℝ)) (x : ℝ) :
    (∫ y, onUnit Q n y * T (n*(x+y))) =
      ∫ y in (0 : ℝ)..1, Q y * T (n*x+y) := by
  let g := fun y : ℝ => Q y * T (n*x+y)
  have hg : Profile g := by
    refine ⟨hq.meas.mul (ht.meas.comp (measurable_const.add measurable_id)),
      fun y => mul_nonneg (hq.nn y) (ht.nn _), fun y => ?_⟩
    exact (mul_le_of_le_one_right (hq.nn y) (ht.top _)).trans (hq.top y)
  have fg : Function.Periodic g 1 := by
    intro y
    unfold g
    rw [fq y, ← add_assoc, ft _]
  rw [onUnit_integral Q n]
  simp only [mul_add]
  exact repeated_integral hg fg hn

/-- Independent repetition in the two input coordinates preserves the joint cost.
The output phase is the sum of the two input phases modulo one. -/
theorem repeated_triple (hp : Profile P) (hq : Profile Q) (ht : Profile T)
    (fp : Function.Periodic P 1) (fq : Function.Periodic Q 1) (ft : Function.Periodic T 1)
    (hn : 0 < (n : ℝ)) :
    triple (onUnit P n) (onUnit Q n) (fun z => T (n*z)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, P x * Q y * T (x+y) := by
  calc
    _ = ∫ x, onUnit P n x * (∫ y, onUnit Q n y * T (n*(x+y))) := by
      unfold triple
      simp_rw [mul_assoc, integral_const_mul]
    _ = ∫ x in (0 : ℝ)..1, row P Q T (n*x) := by
      rw [onUnit_integral P n]
      apply intervalIntegral.integral_congr
      intro x _
      change P (n*x) * (∫ y, onUnit Q n y * T (n*(x+y))) = row P Q T (n*x)
      rw [repeated_row hq ht fq ft hn]
      unfold row
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    _ = _ := repeated_integral (row_profile hp hq ht) (row_periodic fp Q ft) hn

end Arc

open Arc

/-- Two initial arcs and the opposite output arc attain the sharp cost.
The test has exactly the required mass on every sliding window. -/
theorem periodic_attain {p q a h : ℝ} {n : ℕ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) :
    ∃ P Q T : ℝ → ℝ, Band P ∧ Band Q ∧ Profile T ∧
      mass P = p ∧ mass Q = q ∧ Tested T h a ∧ triple P Q T = sharpCost p q a := by
  have hn : 0 < (n : ℝ) := pos_of_mul_pos_left (by rw [he]; exact zero_lt_one) hh.le
  let t := endpoint p q a
  refine ⟨onUnit (arc p p) n, onUnit (arc q q) n, (fun z => arc a t (n*z)),
    onUnit_band (arc_profile p p) n, onUnit_band (arc_profile q q) n,
    (arc_profile a t).comp (g := fun z => n*z) (measurable_const.mul measurable_id),
    onUnit_mass hp hn, onUnit_mass hq hn, repeated_tested ha t hn he, ?_⟩
  exact (repeated_triple (arc_profile p p) (arc_profile q q) (arc_profile a t)
    (arc_periodic p p) (arc_periodic q q) (arc_periodic a t) hn).trans (unit_integral hp hq ha)

/-- The same witnesses with the mesh written as `1/n`. -/
theorem periodic_attain_inv {p q a : ℝ} {n : ℕ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hn : 0 < n) :
    ∃ P Q T : ℝ → ℝ, Band P ∧ Band Q ∧ Profile T ∧
      mass P = p ∧ mass Q = q ∧ Tested T (1/n) a ∧ triple P Q T = sharpCost p q a := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact periodic_attain hp hq ha (div_pos zero_lt_one hn') (mul_div_cancel₀ 1 hn'.ne')

end LocalPollard
