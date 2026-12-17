import GaussianPins.Product
import GaussianPins.Small
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Fourier nondecay on the full limsup set
-/
noncomputable section
open MeasureTheory Measure Set Complex Filter Topology
open scoped FourierTransform
namespace GaussianPins

lemma ac_decay {μ : Measure ℝ} [IsFiniteMeasure μ] (h : μ ≪ volume) :
    Tendsto (fun z : ℝ => ∫ y, wave (z*y) ∂μ) atTop (𝓝 0) := by
  let f : ℝ → ℂ := fun y => ↑((μ.rnDeriv volume y).toReal)
  have e (z : ℝ) : (∫ y, wave (z*y) ∂μ) = 𝓕 f z := by
    rw [← integral_rnDeriv_smul h,Real.fourier_real_eq]
    apply integral_congr_ae
    filter_upwards with y
    rw [mul_comm z]
    exact mul_comm (f y) (wave (y*z))
  simp only [e]
  exact (Real.zero_at_infty_fourier f).mono_left atTop_le_cocompact

lemma phase_limit {f g : ℕ → ℝ} (h : Tendsto (fun j => |f j - g j|) atTop (𝓝 0)) :
    Tendsto (fun j => wave (f j) - wave (g j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => f j - g j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h
  have h1 : Tendsto (fun j => wave (f j-g j)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,wave_zero] using (wave_continuous.tendsto _).comp ht
  have h2 : Tendsto (fun j => wave (f j-g j)-1) atTop (𝓝 0) := by
    simpa using h1.sub_const 1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine (tendsto_zero_iff_norm_tendsto_zero.mp h2).congr' ?_
  filter_upwards with j
  have e := wave_add (f j-g j) (g j)
  rw [sub_add_cancel] at e
  rw [e, ← sub_one_mul, norm_mul,wave_norm,mul_one]

namespace System
variable {m : ℕ} [NeZero m] (S : System m)

/-- Every recurrently aligned projection of the uniform law is purely singular. -/
theorem singular_projection (hb : lattice S.b) (hd : ∀ i, lattice (S.digit i))
    {t : ℕ} (hn : S.N = 5^t) (hm : ¬5 ∣ m) {v : Circle} (hv : v ∈ recurrent S.unit S.N) :
    S.natural.map (project v) ⟂ₘ volume := by
  apply S.pure hb hd v
  rw [S.projected_law]
  intro hac
  let f := project v ∘ S.code
  have hf : Continuous f := (continuous_project v).comp S.code_continuous
  let μ := (productLaw m).map f
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map hf.measurable.aemeasurable
  change μ ≪ volume at hac
  choose k hle hk using hits_often hv
  have ht : Tendsto (fun j => S.N ^ k j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt S.hN).comp (tendsto_atTop_mono hle tendsto_id)
  let a (j : ℕ) := fun x => wave (S.N ^ k j * f x)
  let b (j : ℕ) := S.tone (S.b ^ k j)
  have ha (j : ℕ) : Continuous (a j) := wave_continuous.comp (continuous_const.mul hf)
  have hc (j : ℕ) : Continuous (b j) := S.tone_continuous _
  have hz : Tendsto (fun j => ∫ x, a j x ∂productLaw m) atTop (𝓝 0) := by
    refine ((ac_decay hac).comp ht).congr' ?_
    filter_upwards with j
    exact integral_map hf.measurable.aemeasurable
      (wave_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hclose : Tendsto (fun j => ∫ x, a j x - b j x ∂productLaw m) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _x : ℕ → Fin m, (0:ℂ) ∂productLaw m by simp]
    refine tendsto_integral_of_dominated_convergence
      (F := fun j x => a j x - b j x) (fun _ => 2)
      (fun j => ((ha j).sub (hc j)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro j
      filter_upwards with x
      exact le_trans (norm_sub_le _ _) (by simp [a,b,tone];norm_num)
    · filter_upwards with x
      refine phase_limit (f := fun j => S.N ^ k j * f x)
        (g := fun j => (S.b ^ k j * S.code x).re) ?_
      refine squeeze_zero (fun _ => abs_nonneg _) (fun j =>
        S.displaced S.base_as_product (hk j) (S.code x)) ?_
      simpa using ht.inv_tendsto_atTop.mul_const ‖S.code x‖
  have hh : Tendsto (fun j => ∫ x, a j x - b j x ∂productLaw m)
      atTop (𝓝 (0 - S.moment 1)) := by
    refine (hz.sub_const _).congr' ?_
    filter_upwards with j
    have ia : Integrable (a j) (productLaw m) :=
      (integrable_const (1:ℝ)).mono' (ha j).aestronglyMeasurable
        (Eventually.of_forall (fun _ => (wave_norm _).le))
    have ib : Integrable (b j) (productLaw m) :=
      (integrable_const (1:ℝ)).mono' (hc j).aestronglyMeasurable
        (Eventually.of_forall (fun _ => (wave_norm _).le))
    rw [integral_sub ia ib,← S.integral_periodic hb hd (k j)]
    rfl
  exact S.nonzero_moment hb hd hn hm (by simpa using tendsto_nhds_unique hh hclose)

end System
end GaussianPins
