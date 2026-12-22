import EntropySubgroups.Heat.Derivatives
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Entropy dissipation on a circle of length one

The wrapped density is strictly positive. Joint continuity on compact
time and space rectangles justifies the derivative of the entropy
integral. The boundary term in integration by parts vanishes by periodicity
of both the density and its first derivative.
-/

noncomputable section

open MeasureTheory Real Finset Filter Set
open scoped Topology

namespace EntropySubgroups.Heat

private theorem unit_derivative (F D : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry D))
    (hfd : ∀ t x, HasDerivAt (fun r => F r x) (D t x) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ x in (0 : ℝ)..1, F r x) (∫ x in (0 : ℝ)..1, D t x) t := by
  have hF (s : ℝ) : Continuous (F s) := by
    have h := hf.comp (show Continuous (fun x : ℝ => (s, x)) by fun_prop)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  have hD : Continuous (D t) := by
    have h := hd.comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  let T := Icc (t - 1) (t + 1)
  have ht : T ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (T ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := F) (F' := D)
    (bound := fun _ => C) ht
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (hF t).integrableOn_Ioc hD.aestronglyMeasurable ?_
    (integrable_const _) (ae_of_all _ fun x s _ => hfd s x)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact fun s hs => hC (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩

variable {Ω : Type*} [Fintype Ω]
variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
include hw hs

theorem J_continuous : Continuous (J w Y) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t x => p w Y t x * c w Y t x ^ 2) ?_ 0 1
  exact (p_joint_continuous w Y).mul ((c_joint_continuous w Y hw hs).pow 2)

private theorem entropy_by_parts (t : ℝ) :
    (∫ x in (0 : ℝ)..1, (log (p w Y t x) + 1) * p₂ w Y t x) = -J w Y t := by
  let u := fun x => log (p w Y t x) + 1
  let v := fun x => exp (-t) * p₁ w Y t x
  let d := fun x => exp t * c w Y t x
  have hu : Continuous u :=
    ((p_continuous w Y t).log (fun x => (p_pos w Y hw hs t x).ne')).add continuous_const
  have hv : Continuous v := continuous_const.mul (p₁_continuous w Y t)
  have hd : Continuous d := continuous_const.mul (c_continuous w Y hw hs t)
  have hdu (x : ℝ) : HasDerivAt u (d x) x := by
    have h := ((p_space w Y t x).log (p_pos w Y hw hs t x).ne').add_const 1
    simpa only [u, d, c, mul_div_assoc] using h
  have hdv (x : ℝ) : HasDerivAt v (p₂ w Y t x) x := by
    have h := (p₁_space w Y t x).const_mul (exp (-t))
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h
    exact h
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := u) (v := v) (u' := d) (v' := p₂ w Y t)
    hu.continuousOn hv.continuousOn (fun x _ => hdu x) (fun x _ => hdv x)
    (hd.intervalIntegrable _ _) ((p₂_continuous w Y t).intervalIntegrable _ _)
  have h0 : u 1 = u 0 := by unfold u; rw [(p_periodic w Y t).eq]
  have h1 : v 1 = v 0 := by unfold v; rw [(p₁_periodic w Y t).eq]
  rw [h0, h1, sub_self, zero_sub] at hi
  change (∫ x in (0 : ℝ)..1, u x * p₂ w Y t x) = -J w Y t
  rw [hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [d, v]
  rw [← c_mul_p w Y hw hs t x]
  calc
    _ = (exp t * exp (-t)) * (p w Y t x * c w Y t x ^ 2) := by ring
    _ = _ := by rw [← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Derivative of the differential entropy of the wrapped observation.
The sign corresponds to the standard deviation exp(-t). -/
theorem h_derivative (t : ℝ) : HasDerivAt (h w Y) (-J w Y t) t := by
  have he : h w Y = fun r =>
      ∫ x in (0 : ℝ)..1, -(p w Y r x * log (p w Y r x)) := by
    funext r
    rw [h, intervalIntegral.integral_neg]
  rw [he, ← entropy_by_parts w Y hw hs t]
  have hp := p_joint_continuous w Y
  have hl := hp.log (fun z => (p_pos w Y hw hs z.1 z.2).ne')
  refine unit_derivative
    (fun r x => -(p w Y r x * log (p w Y r x)))
    (fun r x => (log (p w Y r x) + 1) * p₂ w Y r x)
    (hp.mul hl).neg
    ((hl.add (show Continuous (fun _ : ℝ × ℝ => (1 : ℝ)) from continuous_const)).mul
      (p₂_joint_continuous w Y)) ?_ t
  intro r x
  have h := ((Real.hasDerivAt_mul_log (p_pos w Y hw hs r x).ne').comp r (p_time w Y r x)).neg
  simpa only [Function.comp_def, Pi.neg_apply, mul_neg, neg_neg] using h

theorem h_continuous : Continuous (h w Y) :=
  continuous_iff_continuousAt.mpr fun t => (h_derivative w Y hw hs t).continuousAt

theorem h_contDiff : ContDiff ℝ 1 (h w Y) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (h_derivative w Y hw hs t).differentiableAt, ?_⟩
  rw [show deriv (h w Y) = _ from funext fun t => (h_derivative w Y hw hs t).deriv]
  exact (J_continuous w Y hw hs).neg

end EntropySubgroups.Heat
