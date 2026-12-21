import GaussianPins.Examples
import GaussianPins.DarkDimensions
import GaussianPins.ThinLimit

/-! Separate the recurrence criterion from the earlier coprimality test.
The projection argument below follows GaussianPins/Singular.lean at
a8fa4847356d75c72f78172d6a10c7ebc2a9bd36, with the moment hypothesis isolated. -/
noncomputable section
open MeasureTheory Measure Set Complex Filter Topology
open scoped FourierTransform
namespace GaussianPins.System
variable {m : ℕ} [NeZero m] (S : System m)

theorem moment_of_factors (h : ∀ j : ℕ, S.digitMoment (S.b⁻¹ ^ j) ≠ 0) :
    S.moment 1 ≠ 0 := by
  intro hz
  have hzero (j : ℕ) : S.moment (S.b⁻¹ ^ j) = 0 := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      rw [S.recurrence] at ih
      rw [pow_succ]
      exact (mul_eq_zero.mp ih).resolve_left (h j)
  have he := S.moment_at_zero _ (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖S.b⁻¹‖ < 1 by rw [norm_inv,S.hb]; exact S.small))
  simp only [hzero] at he
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds he)

theorem singular_of_moment (hb : lattice S.b) (hd : ∀ i, lattice (S.digit i))
    (hne : S.moment 1 ≠ 0) {v : Circle} (hv : v ∈ recurrent S.unit S.N) :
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
  exact hne (by simpa using tendsto_nhds_unique hh hclose)

end GaussianPins.System
