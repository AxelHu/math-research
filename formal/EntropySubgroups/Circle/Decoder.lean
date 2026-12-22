import EntropySubgroups.Circle.Representative

/-! A variational lower bound, tested on continuous periodic functions. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open Filter Topology

theorem decoder_bound {F P : ℝ → ℝ} (hF : Continuous F) (hF' : ∀ x, 0 < F x)
    (hP : Continuous P) (hP' : ∀ x, 0 < P x) (t y : ℝ) :
    eval t y (fun x => log (F x)) + 1 - (∫ x in (0:ℝ)..1, P x * F x) ≤
    -noiseH t - eval t y (fun x => log (P x)) := by
  let U := fun x => k t (x-y)
  have hU : Continuous U := kc t y
  have hU' : ∀ x, 0 < U x := fun x => k_pos t (x-y)
  have a : IntervalIntegrable (fun x => U x * log (F x)) volume 0 1 :=
    (hU.mul (hF.log fun x => (hF' x).ne')).intervalIntegrable _ _
  have b : IntervalIntegrable U volume 0 1 := hU.intervalIntegrable _ _
  have c₀ : IntervalIntegrable (fun x => P x * F x) volume 0 1 :=
    (hP.mul hF).intervalIntegrable _ _
  have d : IntervalIntegrable (fun x => U x * log (U x)) volume 0 1 :=
    (hU.mul (hU.log fun x => (hU' x).ne')).intervalIntegrable _ _
  have e : IntervalIntegrable (fun x => U x * log (P x)) volume 0 1 :=
    (hU.mul (hP.log fun x => (hP' x).ne')).intervalIntegrable _ _
  have hi (x : ℝ) :
      U x * log (F x) + U x - P x * F x ≤ U x * log (U x) - U x * log (P x) := by
    have hp := mul_pos (hP' x) (hF' x)
    have h := log_le_sub_one_of_pos (div_pos hp (hU' x))
    rw [log_div hp.ne' (hU' x).ne', log_mul (hP' x).ne' (hF' x).ne'] at h
    have hh := mul_le_mul_of_nonneg_right h (hU' x).le
    rw [sub_mul _ (1:ℝ), div_mul_cancel₀ _ (hU' x).ne'] at hh
    linarith only [hh]
  have h := intervalIntegral.integral_mono zero_le_one ((a.add b).sub c₀) (d.sub e) hi
  rw [intervalIntegral.integral_sub (a.add b) c₀, intervalIntegral.integral_add a b,
    intervalIntegral.integral_sub d e] at h
  simpa only [U, integral_k, shift_log_noise, eval] using h

variable {Ω : Type*} [Fintype Ω]

theorem log_mixture (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (t : ℝ) :
    (∑ i, w i * eval t (Y i) (fun x => log (p w Y t x))) = -h w Y t := by
  have hc := (p_continuous w Y t).log fun x => (p_pos w Y hw hs t x).ne'
  rw [eval_mixture w Y hc, h, neg_neg]

theorem eventual_decoder (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (hf : ∀ x, 0 < F x) {a : ℝ} (y : ℝ)
    (ht : a < log (F y) + 1 - ∑ i, w i * F (Y i)) :
    ∀ᶠ t in atTop, a ≤ -noiseH t - eval t y (fun x => log (p w Y t x)) := by
  have h₁ := eval_limit (hc.log fun x => (hf x).ne') (hp.comp log) y
  have h₂ : Tendsto (fun t => ∑ i, w i * eval t (Y i) F) atTop
      (𝓝 (∑ i, w i * F (Y i))) :=
    tendsto_finset_sum _ fun i _ => (eval_limit hc hp (Y i)).const_mul _
  filter_upwards [((h₁.add_const 1).sub h₂).eventually (lt_mem_nhds ht)] with t he
  refine le_trans he.le ?_
  rw [eval_mixture w Y hc]
  exact decoder_bound hc hf (p_continuous w Y t) (p_pos w Y hw hs t) t y

end EntropySubgroups.Circle
