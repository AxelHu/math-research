import EntropyIncrements.Heat.RateBounds

/-!
# The first derivative of the Fisher curve

Write s for the observed score and g for the realized noise. Projection
gives M = E[-2gs - s²]. In differentiating this representation, the
factor g + s is conditionally centred. Consequently the third moment
cancels before integration, leaving twice the expectation of v² - v for
the posterior variance v. This gives both the variance formula and the
equivalent expression in terms of the spatial log-density derivative.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology NNReal

namespace EntropyIncrements.Gauss

variable {Ω : Type*} [Fintype Ω]

namespace Moving

/-- At a fixed observation, the average of the direct derivative depends
only on the first two moments. The third-moment term cancels exactly. -/
private theorem direct_sum (p z : Ω → ℝ) (s q r : ℝ)
    (h1 : s * (∑ i, p i) = ∑ i, p i * z i)
    (h2 : q * (∑ i, p i) = ∑ i, p i * (z i)^2) :
    (∑ i, p i * (-2 * (-z i + s) * scoreRate s q r (-z i))) =
      ∑ i, p i * (2 * ((q - s^2)^2 - (q - s^2))) := by
  have hlin : (∑ i, p i * (s - z i)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← h1]
    ring
  have hquad : (∑ i, p i * (s - z i)^2) = (q - s^2) * ∑ i, p i := by
    calc
      _ = s^2 * (∑ i, p i) - 2 * s * (∑ i, p i * z i) + ∑ i, p i * (z i)^2 := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← h1, ← h2]; ring
  calc
    _ = -2 * (1 - (q - s^2)) * (∑ i, p i * (s - z i)^2) -
        2 * (s * (2 * q - s^2) - r) * (∑ i, p i * (s - z i)) := by
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold scoreRate
      ring
    _ = _ := by rw [hlin, hquad, ← sum_mul]; ring

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

theorem integrable_of_budget (i : Ω) (t : ℝ) {f : ℝ → ℝ} (hc : Continuous f)
    (hb : ∀ g, |f g| ≤ budget w Y i t g) : Integrable f std := by
  refine (budget_integrable w Y hw hw1 i t).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hb g

theorem projected_integrable (i : Ω) (t : ℝ) : Integrable (projected w Y i t) std :=
  integrable_of_budget w Y hw hw1 i t (projected_continuous w Y hw hw1 i t)
    (projected_bound w Y hw hw1 i t)

private theorem objective_integrable (i : Ω) (t : ℝ) : Integrable (objective w Y i t) std := by
  have hs := sample_memLp w Y hw hw1 t i
  exact ((std_mem.integrable_mul hs).const_mul (-2)).sub hs.integrable_sq

private theorem objective_mean (t : ℝ) :
    (∑ i, w i * ∫ g, objective w Y i t g ∂std) = fisher w Y t := by
  calc
    _ = -2 * (∑ i, w i * ∫ g, g * sample w Y t i g ∂std) - fisher w Y t := by
      unfold fisher
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hs := sample_memLp w Y hw hw1 t i
      have h : Integrable (fun g => g * sample w Y t i g) std := std_mem.integrable_mul hs
      unfold objective
      rw [integral_sub (h.const_mul (-2)) hs.integrable_sq, integral_const_mul]
      ring
    _ = _ := by rw [noise_mul_sample w Y hw hw1]; ring

private theorem project_direct (t : ℝ) :
    (∑ i, w i * ∫ g, direct w Y i t g ∂std) =
      ∑ i, w i * ∫ g, projected w Y i t g ∂std := by
  let u := fun i => exp t * Y i
  have ha := integral_observation w u (fun i => direct w Y i t)
    (fun i => integrable_of_budget w Y hw hw1 i t (direct_continuous w Y hw hw1 i t)
      (direct_bound w Y hw hw1 i t))
  have hb := integral_observation w u (fun i => projected w Y i t)
    (fun i => projected_integrable w Y hw hw1 i t)
  rw [ha, hb]
  apply integral_congr_ae
  filter_upwards with x
  simp only [u, direct, projected, along, sample, sub_add_cancel, posteriorPower_two]
  congr 1
  simpa only [neg_sub] using direct_sum
    (fun i => w i * bell (x - exp t * Y i)) (fun i => exp t * Y i - x)
    (score w Y t x) (posteriorSq w Y t x) (posteriorPower w Y 3 t x)
    (score_mul_mix w Y hw hw1 t x) (posteriorSq_mul_mix w Y hw hw1 t x)

/-- A single differentiation rule handles both the original variational
expression and its projected derivative. -/
theorem mean_derivative (F R : Ω → ℝ → ℝ → ℝ)
    (hc : ∀ i s, Continuous (F i s)) (hi : ∀ i s, Integrable (F i s) std)
    (hr : ∀ i s, Continuous (R i s)) (hb : ∀ i s g, |R i s g| ≤ budget w Y i s g)
    (hd : ∀ i s g, HasDerivAt (fun r => F i r g) (R i s g) s) (t : ℝ) :
    HasDerivAt (fun s => ∑ i, w i * ∫ g, F i s g ∂std)
      (∑ i, w i * ∫ g, R i t g ∂std) t := by
  have h (i : Ω) : HasDerivAt (fun s => ∫ g, F i s g ∂std) (∫ g, R i t g ∂std) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := std) (F := F i) (F' := R i) (bound := guard (w i))
      (s := Set.univ) (x₀ := t) univ_mem
      (Eventually.of_forall fun s => (hc i s).aestronglyMeasurable)
      (hi i t) (hr i t).aestronglyMeasurable ?_
      (guard_integrable _) (ae_of_all _ fun g s _ => hd i s g)).2
    refine ae_of_all _ fun g s _ => ?_
    rw [Real.norm_eq_abs]
    exact (hb i s g).trans (budget_le_guard w Y hw hw1 i s g)
  exact HasDerivAt.fun_sum (u := univ) (fun i _ => (h i).const_mul (w i))

theorem fisher_derivative_projected (t : ℝ) :
    HasDerivAt (fisher w Y) (∑ i, w i * ∫ g, projected w Y i t g ∂std) t := by
  have h := mean_derivative w Y hw hw1 (objective w Y) (direct w Y)
    (objective_continuous w Y hw hw1) (objective_integrable w Y hw hw1)
    (direct_continuous w Y hw hw1) (direct_bound w Y hw hw1)
    (objective_derivative w Y hw hw1) t
  simp only [objective_mean w Y hw hw1, project_direct w Y hw hw1] at h
  exact h

theorem projected_mean_continuous :
    Continuous (fun t => ∑ i, w i * ∫ g, projected w Y i t g ∂std) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_finset_sum univ fun i _ => Tendsto.const_mul (w i) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F := projected w Y i) (f := projected w Y i t) (guard (w i))
    (Eventually.of_forall fun s => (projected_continuous w Y hw hw1 i s).aestronglyMeasurable)
    ?_ (guard_integrable _) (ae_of_all _ fun g =>
      (projected_continuous_time w Y hw hw1 i g).tendsto t)
  refine Eventually.of_forall fun s => ae_of_all _ fun g => ?_
  rw [Real.norm_eq_abs]
  exact (projected_bound w Y hw hw1 i s g).trans (budget_le_guard w Y hw hw1 i s g)

end Moving

open Moving

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

/-- Logarithmic time derivative in terms of the conditional noise variance. -/
theorem fisher_hasDerivAt (t : ℝ) :
    HasDerivAt (fisher w Y)
      (∑ i, w i * ∫ g, 2 * (posteriorVar w Y t (g + exp t * Y i)^2 -
        posteriorVar w Y t (g + exp t * Y i)) ∂std) t :=
  fisher_derivative_projected w Y hw hw1 t

theorem fisher_deriv_eq (t : ℝ) :
    deriv (fisher w Y) t =
      ∑ i, w i * ∫ g, 2 * (posteriorVar w Y t (g + exp t * Y i)^2 -
        posteriorVar w Y t (g + exp t * Y i)) ∂std :=
  (fisher_hasDerivAt w Y hw hw1 t).deriv

theorem fisher_contDiff : ContDiff ℝ 1 (fisher w Y) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (fisher_hasDerivAt w Y hw hw1 t).differentiableAt, ?_⟩
  rw [show deriv (fisher w Y) = _ from funext fun t =>
    (fisher_derivative_projected w Y hw hw1 t).deriv]
  exact projected_mean_continuous w Y hw hw1

theorem fisher_deriv_bound (t : ℝ) :
    |deriv (fisher w Y) t| ≤ (fisherCurvatureBound : ℝ) := by
  rw [(fisher_derivative_projected w Y hw hw1 t).deriv]
  exact mean_bound w Y hw hw1 (fun i => projected w Y i t) t
    (fun i => projected_continuous w Y hw hw1 i t) (fun i => projected_bound w Y hw hw1 i t)

theorem posteriorVar_integrable (t : ℝ) (i : Ω) :
    Integrable (fun g => posteriorVar w Y t (g + exp t * Y i)) std :=
  (posteriorSq_integrable w Y hw hw1 t i).sub (sample_memLp w Y hw hw1 t i).integrable_sq

theorem posteriorVar_mean (t : ℝ) :
    (∑ i, w i * ∫ g, posteriorVar w Y t (g + exp t * Y i) ∂std) = 1 - fisher w Y t := by
  rw [← posteriorSq_mean w Y hw hw1 t]
  unfold fisher
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  exact congrArg (w i * ·) (integral_sub (posteriorSq_integrable w Y hw hw1 t i)
    (sample_memLp w Y hw hw1 t i).integrable_sq)

/-- The equivalent spatial score formula. The spatial derivative of the
score at the observation is the posterior variance minus one. -/
theorem fisher_deriv_formula (t : ℝ) :
    deriv (fisher w Y) t = -2 * fisher w Y t +
      2 * ∑ i, w i * ∫ g, (posteriorVar w Y t (g + exp t * Y i) - 1)^2 ∂std := by
  have h (i : Ω) :
      (∫ g, (posteriorVar w Y t (g + exp t * Y i) - 1)^2 ∂std) =
      (∫ g, projected w Y i t g ∂std) / 2 -
        (∫ g, posteriorVar w Y t (g + exp t * Y i) ∂std) + 1 := by
    have hp := (projected_integrable w Y hw hw1 i t).div_const 2
    have hv := posteriorVar_integrable w Y hw hw1 t i
    calc
      _ = ∫ g, (projected w Y i t g / 2 - posteriorVar w Y t (g + exp t * Y i) + 1) ∂std := by
        apply integral_congr_ae
        filter_upwards with g
        simp only [projected, along_two, posteriorVar, sample]
        ring
      _ = _ := by
        have hi : Integrable (fun g => projected w Y i t g / 2 -
            posteriorVar w Y t (g + exp t * Y i)) std := hp.sub hv
        rw [integral_add hi (integrable_const _), integral_sub hp hv, integral_div]
        simp
  have he :
      (∑ i, w i * ∫ g, (posteriorVar w Y t (g + exp t * Y i) - 1)^2 ∂std) =
      (∑ i, w i * ∫ g, projected w Y i t g ∂std) / 2 -
        (∑ i, w i * ∫ g, posteriorVar w Y t (g + exp t * Y i) ∂std) + ∑ i, w i := by
    rw [Finset.sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [h i]
    ring
  rw [he, hw1, posteriorVar_mean w Y hw hw1, (fisher_derivative_projected w Y hw hw1 t).deriv]
  ring

end EntropyIncrements.Gauss
