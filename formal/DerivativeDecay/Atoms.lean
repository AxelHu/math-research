import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Filter MeasureTheory
open scoped Topology BigOperators

namespace DerivativeDecay.Atoms

private noncomputable def avg (z : ℂ) (N : ℕ) : ℂ :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, z ^ n

private lemma avg_bound {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) : ‖avg z N‖ ≤ 1 := by
  have hs : ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ (N : ℝ) := by
    simpa [norm_pow, hz] using (norm_sum_le (Finset.range N) (fun n => z ^ n))
  calc ‖avg z N‖ = (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, z ^ n‖ := by
          simp [avg]
       _ ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hs (by positivity)
       _ ≤ 1 := by by_cases h : N = 0 <;> simp [h]

private lemma avg_tendsto {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (avg z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  split_ifs with h
  · subst z
    change Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, (1 : ℂ) ^ n) atTop (𝓝 1)
    simpa only [one_pow] using
      (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop (α := ℕ))).cesaro_smul
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖ : ℝ))
      (fun n => norm_nonneg _) (fun N => ?_)
    have hn : ‖z ^ N - 1‖ ≤ 2 := by
      simpa [norm_pow, hz, ← one_add_one_eq_two] using norm_sub_le (z ^ N) (1 : ℂ)
    calc ‖avg z N‖ = (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖) := by
           simp [avg, geom_sum_eq h]
         _ ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
         _ = _ := by ring

/-- The mass of the unit-phase level set is captured by Cesàro averages of moments. -/
private theorem phase_one_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (W : Ω → ℂ) (hW : Measurable W) (hunit : ∀ ω, ‖W ω‖ = 1)
    (hdec : Tendsto (fun n : ℕ => ∫ ω, W ω ^ n ∂μ) atTop (𝓝 0)) :
    μ {ω | W ω = 1} = 0 := by
  classical
  let S := {ω | W ω = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun hW measurable_const
  have hInt (n : ℕ) : Integrable (fun ω => W ω ^ n) μ :=
    Integrable.of_bound (hW.pow_const n).aestronglyMeasurable 1 <|
      ae_of_all μ (fun ω => by simp [norm_pow, hunit])
  have hD : Tendsto (fun N => ∫ ω, avg (W ω) N ∂μ) atTop
      (𝓝 (∫ ω, S.indicator (fun _ => (1 : ℂ)) ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro N
      unfold avg
      exact (Measurable.const_smul (Finset.measurable_sum _ (fun n _ => hW.pow_const n)) ((N : ℝ)⁻¹)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun N => ae_of_all μ (fun ω => avg_bound (hunit ω) N)
    · exact ae_of_all μ (fun ω => by simpa [S, Set.indicator] using avg_tendsto (hunit ω))
  have h0 : Tendsto (fun N => ∫ ω, avg (W ω) N ∂μ) atTop (𝓝 0) := by
    apply hdec.cesaro_smul.congr (fun N => ?_)
    unfold avg
    symm
    calc (∫ ω, (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, W ω ^ n ∂μ) =
          (N : ℝ)⁻¹ • ∫ ω, ∑ n ∈ Finset.range N, W ω ^ n ∂μ :=
        integral_smul _ _
      _ = _ := congrArg (fun v : ℂ => (N : ℝ)⁻¹ • v)
        (integral_finset_sum (Finset.range N) (fun n _ => hInt n))
  have hh := tendsto_nhds_unique hD h0
  rw [integral_indicator_const _ hS] at hh
  apply (measureReal_eq_zero_iff (μ := μ) (s := S)).mp
  exact (smul_eq_zero.mp hh).resolve_right one_ne_zero

/-- Rajchman decay at the nonnegative integer frequencies alone rules out every real atom.
The statement in fact holds for an arbitrary finite measure. -/
theorem levelSet_null_of_fourier_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (hdec : Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((n : ℂ) * ((X ω : ℂ) * Complex.I)) ∂μ)
      atTop (𝓝 0)) (t : ℝ) : μ {ω | X ω = t} = 0 := by
  let Y := fun ω => Complex.exp ((X ω : ℂ) * Complex.I)
  let z := (Complex.exp ((t : ℂ) * Complex.I))⁻¹
  have hY : Measurable Y :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hX).mul_const _)
  have hy (ω) : ‖Y ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz : ‖z‖ = 1 := by simp [z, norm_inv, Complex.norm_exp_ofReal_mul_I]
  have hMom : Tendsto (fun n : ℕ => ∫ ω, Y ω ^ n ∂μ) atTop (𝓝 0) := by
    simpa only [Y, Complex.exp_nat_mul] using hdec
  have hphase : Tendsto (fun n : ℕ => ∫ ω, (z * Y ω) ^ n ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp hMom).congr (fun n => ?_)
    have heq : (∫ ω, (z * Y ω) ^ n ∂μ) = z ^ n * ∫ ω, Y ω ^ n ∂μ := by
      simp only [mul_pow]
      exact integral_const_mul _ _
    change ‖∫ ω, Y ω ^ n ∂μ‖ = ‖∫ ω, (z * Y ω) ^ n ∂μ‖
    rw [heq, norm_mul, norm_pow, hz, one_pow, one_mul]
  apply measure_mono_null (t := {ω | z * Y ω = 1}) _ <|
    phase_one_null μ (fun ω => z * Y ω) (hY.const_mul _) (fun ω => by simp [hz, hy]) hphase
  intro ω h
  change X ω = t at h
  change z * Y ω = 1
  simp [z, Y, h, Complex.exp_ne_zero]

end DerivativeDecay.Atoms
