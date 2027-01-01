import Slices.Balls
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! # Detecting the singular part and choosing a joint density -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Ratios

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (B : Measure F) [IsFiniteMeasure B]

def rad (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

lemma rad_limit : Tendsto rad atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n ↦ rad_pos n⟩

def count (ν B : Measure F) (n : ℕ) :=
  pairs B (rad n) / ν (closedBall 0 (rad n))

def bill (ν B : Measure F) := liminf (count ν B) atTop

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
lemma size_pos (n : ℕ) : ν (closedBall 0 (rad n)) ≠ 0 :=
  (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds 0 (rad_pos n))).ne'

lemma ratio_limit :
    ∀ᵐ x ∂B, Tendsto (fun n ↦ B (closedBall x (rad n)) / ν (closedBall 0 (rad n))) atTop
      (𝓝 ((ν.rnDeriv B x)⁻¹)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν B] with x hx
  refine ((hx.comp rad_limit).inv).congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply,ν.addHaar_closedBall_center]
  exact ENNReal.inv_div (.inr measure_closedBall_lt_top.ne) (.inr (size_pos ν _))

lemma size_meas (n : ℕ) : Measurable (fun x ↦ B (closedBall x (rad n))) := by
  have hm : MeasurableSet {p : F × F | dist p.2 p.1 ≤ rad n} :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  exact measurable_measure_prodMk_left hm

theorem differentiation :
    (∫⁻ x, (ν.rnDeriv B x)⁻¹ ∂B) ≤ bill ν B := by
  let f := fun n x ↦ B (closedBall x (rad n)) / ν (closedBall 0 (rad n))
  have hm (n) : Measurable (f n) := (size_meas B n).div_const _
  have hi (n) : (∫⁻ x, f n x ∂B) = count ν B n := by
    simp only [count,f,div_eq_mul_inv,lintegral_mul_const _ (size_meas B n),balls]
  have hh := lintegral_liminf_le (μ := B) hm
  simp only [hi] at hh
  refine (le_of_eq (lintegral_congr_ae ?_)).trans hh
  filter_upwards [ratio_limit ν B] with x hx
  exact hx.liminf_eq.symm

end Ratios

section Density

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (B : Measure F) [IsFiniteMeasure B]

theorem absolutely (hb : bill ν B ≠ ∞) : B ≪ ν := by
  have hl := differentiation ν B
  have hm : Measurable (fun x ↦ (ν.rnDeriv B x)⁻¹) := (ν.measurable_rnDeriv B).inv
  have ht := ae_lt_top hm (ne_top_of_le_ne_top hb hl)
  have hp : ∀ᵐ x ∂B, ν.rnDeriv B x ≠ 0 :=
    ht.mono fun _ h ↦ ENNReal.inv_ne_top.mp h.ne
  exact (withDensity_absolutelyContinuous' (ν.measurable_rnDeriv B).aemeasurable hp).trans
    (Measure.absolutelyContinuous_of_le (ν.withDensity_rnDeriv_le B))

theorem square_energy (hb : bill ν B ≠ ∞) :
    (∫⁻ x, (B.rnDeriv ν x)^2 ∂ν) ≤ bill ν B := by
  have hac := absolutely ν B hb
  have he := lintegral_withDensity_eq_lintegral_mul ν
    (B.measurable_rnDeriv ν) (B.measurable_rnDeriv ν)
  rw [Measure.withDensity_rnDeriv_eq _ _ hac] at he
  simp only [Pi.mul_apply] at he
  simp only [pow_two]
  rw [← he]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (differentiation ν B)
  filter_upwards [Measure.inv_rnDeriv hac] with x hx
  change (B.rnDeriv ν x)⁻¹ = ν.rnDeriv B x at hx
  rw [← hx,inv_inv]

end Density

section Version

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (B : Measure F) [IsFiniteMeasure B]
variable {P Ω : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    {Y : P → Ω → F} (hY : Measurable (Function.uncurry Y))
    (σ : Measure Ω) [IsFiniteMeasure σ]

def density (ν B : Measure F) (x : F) :=
  liminf (fun n ↦ B (closedBall x (rad n)) / ν (closedBall 0 (rad n))) atTop

omit [ν.IsAddHaarMeasure] in
lemma density_meas : Measurable (density ν B) :=
  Measurable.liminf (fun n ↦ (size_meas B n).div_const _)

lemma version : density ν B =ᶠ[ae ν] B.rnDeriv ν := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv B ν] with x hx
  have hn := hx.comp rad_limit
  simp only [ν.addHaar_closedBall_center] at hn
  exact hn.liminf_eq

lemma law (h : B ≪ ν) : ν.withDensity (density ν B) = B :=
  (withDensity_congr_ae (version ν B)).trans (B.withDensity_rnDeriv_eq ν h)

lemma energy_le : (∫⁻ x, density ν B x ^ 2 ∂ν) ≤ bill ν B := by
  by_cases hh : bill ν B = ∞
  · rw [hh]; exact le_top
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (square_energy ν B hh)
  filter_upwards [version ν B] with x hx
  rw [hx]

include hY in
omit [ν.IsAddHaarMeasure] in
theorem measurable_version :
    Measurable (fun z : P × F ↦ density ν (σ.map (Y z.1)) z.2) := by
  have hm (n : ℕ) :
      MeasurableSet {z : (P × F) × Ω | dist (Y z.1.1 z.2) z.1.2 ≤ rad n} :=
    measurableSet_le ((hY.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).dist
      (measurable_snd.comp measurable_fst)) measurable_const
  apply Measurable.liminf
  intro n
  have he (z : P × F) : σ.map (Y z.1) (closedBall z.2 (rad n)) =
      σ (Prod.mk z ⁻¹' {z : (P × F) × Ω | dist (Y z.1.1 z.2) z.1.2 ≤ rad n}) := by
    have hh : Measurable (Y z.1) := hY.comp measurable_prodMk_left
    rw [Measure.map_apply hh measurableSet_closedBall]
    rfl
  simp only [he]
  exact (measurable_measure_prodMk_left (hm n)).div_const _

end Version

end Slices
end
