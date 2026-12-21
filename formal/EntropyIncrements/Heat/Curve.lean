import EntropyIncrements.Heat.Endpoint
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The entropy curve of a finite Gaussian observation

The time derivative is obtained directly from the moving components and
the projection formula. Both ends use the same time-independent envelopes.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped Topology

namespace EntropyIncrements.Gauss

variable {Ω : Type*} [Fintype Ω]
variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

theorem integral_info_derivative (i : Ω) (t : ℝ) :
    HasDerivAt (fun s => ∫ g, info w Y i s g ∂std) (∫ g, infoRate w Y i t g ∂std) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := std) (F := info w Y i) (F' := infoRate w Y i)
    (bound := fun g => 2 * (g^2 + 2 / w i))
    (s := Set.univ) (x₀ := t) univ_mem
    (Eventually.of_forall fun s => (info_continuous w Y hw hw1 i s).aestronglyMeasurable)
    (info_integrable w Y hw hw1 i t)
    (infoRate_continuous w Y hw hw1 i t).aestronglyMeasurable ?_
    ((std_square_add_integrable (2 / w i)).const_mul 2) ?_).2
  · filter_upwards with g
    intro s _
    rw [Real.norm_eq_abs]
    exact infoRate_abs_le w Y hw hw1 i s g
  · exact ae_of_all _ fun g s _ => info_hasDerivAt w Y hw hw1 i s g

/-- Logarithmic time derivative, with no distinctness assumption on the signal. -/
theorem curve_derivative (t : ℝ) :
    HasDerivAt (curve w Y) (1 - fisher w Y t) t := by
  rw [← mean_infoRate w Y hw hw1 t]
  exact HasDerivAt.fun_sum (u := univ)
    (fun i _ => (integral_info_derivative w Y hw hw1 i t).const_mul (w i))

private theorem curve_tendsto {l : Filter ℝ} [l.IsCountablyGenerated] (L : Ω → ℝ)
    (h : ∀ i g, Tendsto (fun t => info w Y i t g) l (𝓝 (L i))) :
    Tendsto (curve w Y) l (𝓝 (∑ i, w i * L i)) := by
  change Tendsto (fun t => ∑ i, w i * ∫ g, info w Y i t g ∂std) l _
  refine tendsto_finset_sum univ fun i _ => Tendsto.const_mul (w i) ?_
  have hi : (∫ _ : ℝ, L i ∂std) = L i := by simp
  rw [← hi]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := info w Y i) (f := fun _ => L i) (fun g => g^2 + |log (w i)|)
    (Eventually.of_forall fun s => (info_continuous w Y hw hw1 i s).aestronglyMeasurable)
    ?_ (std_square_add_integrable _) (ae_of_all _ (h i))
  refine Eventually.of_forall fun s => ae_of_all _ fun g => ?_
  rw [Real.norm_eq_abs]
  exact info_abs_le w Y hw hw1 i s g

theorem curve_start : Tendsto (curve w Y) atBot (𝓝 0) := by
  simpa only [mul_zero, Finset.sum_const_zero] using
    curve_tendsto w Y hw hw1 (fun _ => 0) (info_start w Y hw1)

/-- At high signal the limit is the entropy of the observed signal.
The mass in the logarithm includes all labels having the same value. -/
theorem curve_finish : Tendsto (curve w Y) atTop (𝓝 (entropy w Y)) :=
  curve_tendsto w Y hw hw1 (fun i => -log (atom w Y i)) (info_finish w Y hw)

private theorem fisher_tendsto {l : Filter ℝ} [l.IsCountablyGenerated] (L : Ω → ℝ → ℝ)
    (h : ∀ i g, Tendsto (fun t => sample w Y t i g) l (𝓝 (L i g))) :
    Tendsto (fisher w Y) l (𝓝 (∑ i, w i * ∫ g, L i g ^ 2 ∂std)) := by
  unfold fisher
  refine tendsto_finset_sum univ fun i _ => Tendsto.const_mul (w i) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t g => sample w Y t i g ^ 2) (f := fun g => L i g ^ 2)
    (fun g => g^2 + 2 / w i)
    (Eventually.of_forall fun t => ((sample_continuous w Y hw hw1 t i).pow 2).aestronglyMeasurable)
    ?_ (std_square_add_integrable _) (ae_of_all _ fun g => (h i g).pow 2)
  refine Eventually.of_forall fun t => ae_of_all _ fun g => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sample_sq_le w Y hw hw1 t i g

theorem fisher_continuous : Continuous (fisher w Y) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact fisher_tendsto w Y hw hw1 (sample w Y t)
    (fun i g => (sample_continuous_time w Y hw hw1 i g).tendsto t)

theorem fisher_start : Tendsto (fisher w Y) atBot (𝓝 1) := by
  simpa only [neg_sq, std_sq, mul_one, hw1] using
    fisher_tendsto w Y hw hw1 (fun _ g => -g) (sample_start w Y hw1)

theorem fisher_finish : Tendsto (fisher w Y) atTop (𝓝 1) := by
  simpa only [neg_sq, std_sq, mul_one, hw1] using
    fisher_tendsto w Y hw hw1 (fun _ g => -g) (sample_finish w Y hw)

end EntropyIncrements.Gauss
