/-
The Jensen step uses the polynomial circle-average API of Mathlib.
The null-set argument is adapted from Mathlib.Analysis.Polynomial.MahlerMeasure
(Copyright 2025 Fabrizio Barroero, Apache License 2.0).
-/
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Tactic

/-!
# Mahler measure versus the Euclidean coefficient norm

Apply Jensen once to the square polynomial. Parseval then gives the
squared-coefficient estimate, with no extraneous degree factor.
-/

open Polynomial Real Filter MeasureTheory Set
open scoped Polynomial

namespace TwoStrips

noncomputable section

private theorem mahler_le_circle_average (p : ℂ[X]) (hp : p ≠ 0) :
    p.mahlerMeasure ≤ circleAverage (fun z => ‖p.eval z‖) 0 1 := by
  letI : IsFiniteMeasure (volume.restrict (uIoc 0 (2 * π))) := by
    rw [uIoc_of_le (by positivity)]
    infer_instance
  letI : NeZero (volume (uIoc 0 (2 * π))) := ⟨by simp⟩
  let f : ℝ → ℝ := fun θ => ‖p.eval (circleMap 0 1 θ)‖
  have hc : Continuous f := by unfold f; fun_prop
  have hpos : ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 (2 * π)), 0 < f θ := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    apply Set.Finite.measure_zero
    simp only [f, norm_pos_iff, ne_eq, compl_setOf, Classical.not_imp, Decidable.not_not]
    refine Set.Finite.of_finite_image (f := circleMap 0 1) ?_ ?_
    · apply p.roots.finite_toSet.subset
      rintro z ⟨θ, hθ, rfl⟩
      exact (mem_roots hp).mpr hθ.2
    · exact Set.InjOn.mono (fun _ hθ => hθ.1) (injOn_circleMap_of_abs_sub_le
        one_ne_zero (by simp [abs_of_pos pi_pos]))
  have ha : (fun θ => exp (log (f θ))) =ᵐ[volume.restrict (uIoc 0 (2 * π))] f :=
    hpos.mono fun θ hθ => exp_log hθ
  rw [mahlerMeasure, if_pos hp, logMahlerMeasure, circleAverage_eq_intervalAverage,
    circleAverage_eq_intervalAverage]
  calc
    exp (⨍ θ : ℝ in 0..(2*π), log (f θ)) ≤
        ⨍ θ : ℝ in 0..(2*π), exp (log (f θ)) := by
      refine convexOn_exp.map_average_le continuousOn_exp isClosed_univ (by simp) ?_ ?_
      · rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * Real.pi)]
        exact p.intervalIntegrable_mahlerMeasure.1
      · exact (integrable_congr ha).mpr hc.integrableOn_uIoc
    _ = ⨍ θ : ℝ in 0..(2*π), f θ := average_congr ha

/-- Squared Landau estimate, retaining the actual coefficient sum. -/
theorem mahler_sq_le_coeff (p : ℂ[X]) :
    p.mahlerMeasure^2 ≤ ∑ i ∈ p.support, ‖p.coeff i‖^2 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [sq, ← mahlerMeasure_mul, p.sum_sq_norm_coeff_eq_circleAverage]
  simpa only [eval_mul, norm_mul, pow_two] using
    mahler_le_circle_average (p*p) (mul_ne_zero hp hp)

/-- The estimate on any interval containing the support. -/
theorem mahler_sq_le_range (p : ℂ[X]) {n : ℕ} (hn : p.natDegree < n) :
    p.mahlerMeasure^2 ≤ ∑ i ∈ Finset.range n, ‖p.coeff i‖^2 := by
  apply (mahler_sq_le_coeff p).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro j hj
  rw [Finset.mem_range]
  exact lt_of_le_of_lt (le_natDegree_of_ne_zero (mem_support_iff.mp hj)) hn

/-- Every monic multiple of p has coefficient norm at least M(p). -/
theorem monic_multiple_lower (p q : ℂ[X]) (hq : q.Monic) {n : ℕ}
    (hn : (p*q).natDegree < n) :
    p.mahlerMeasure^2 ≤ ∑ i ∈ Finset.range n, ‖(p*q).coeff i‖^2 := by
  have h1 : 1 ≤ q.mahlerMeasure := by
    simpa [hq.leadingCoeff] using q.leading_coeff_le_mahlerMeasure
  apply le_trans _ (mahler_sq_le_range (p*q) hn)
  rw [mahlerMeasure_mul]
  exact pow_le_pow_left₀ (mahlerMeasure_nonneg p)
    (le_mul_of_one_le_right (mahlerMeasure_nonneg p) h1) _

end
end TwoStrips
