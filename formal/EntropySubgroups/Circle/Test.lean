import EntropySubgroups.Heat.Upper
import EntropySubgroups.Defs
import Mathlib.Topology.Instances.AddCircle.Real

/-! Testing a continuous function at a noisy point of the circle. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open Filter Topology

abbrev Torus := AddCircle (1:ℝ)

def eval (t y : ℝ) (F : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, k t (x-y) * F x

theorem kc (t y : ℝ) : Continuous (fun x => k t (x-y)) :=
  (k_continuous t).comp (continuous_id.sub continuous_const)

theorem eval_pos {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (t y : ℝ) : 0 < eval t y F := by
  have h (x : ℝ) := mul_pos (k_pos t (x-y)) (hp x)
  exact intervalIntegral.integral_pos zero_lt_one ((kc t y).mul hc).continuousOn
    (fun x _ => (h x).le) ⟨0, ⟨le_rfl,zero_le_one⟩, h 0⟩

theorem eval_sub {F H : ℝ → ℝ} (hc : Continuous F) (hc' : Continuous H)
    (t y : ℝ) : eval t y (fun x => F x - H x) = eval t y F - eval t y H := by
  simp only [eval, mul_sub]
  exact intervalIntegral.integral_sub (((kc t y).mul hc).intervalIntegrable _ _)
    (((kc t y).mul hc').intervalIntegrable _ _)

theorem eval_log_le {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (t y : ℝ) : eval t y (fun x => log (F x)) ≤ log (eval t y F) := by
  let a := eval t y F
  have ha : 0 < a := eval_pos hc hp t y
  have hlog := hc.log (fun x => (hp x).ne')
  have hu : eval t y (fun x => log (F x)) ≤
      ∫ x in (0:ℝ)..1, (log a - 1) * k t (x-y) + (k t (x-y) * F x) / a := by
    have hb : Continuous (fun x => (log a - 1) * k t (x-y) + k t (x-y)*F x / a) :=
      (continuous_const.mul (kc t y)).add (((kc t y).mul hc).div_const _)
    refine intervalIntegral.integral_mono zero_le_one
      (((kc t y).mul hlog).intervalIntegrable _ _) (hb.intervalIntegrable _ _) (fun x => ?_)
    have hx := log_le_sub_one_of_pos (div_pos (hp x) ha)
    rw [log_div (hp x).ne' ha.ne'] at hx
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hx (k_pos t (x-y)).le]
  rw [intervalIntegral.integral_add (f := fun x => (log a - 1) * k t (x-y))
    (g := fun x => k t (x-y)*F x / a)
    ((continuous_const.mul (kc t y)).intervalIntegrable _ _)
    ((((kc t y).mul hc).div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_k, intervalIntegral.integral_div] at hu
  change _ ≤ (log a - 1) * 1 + a / a at hu
  simpa only [div_self ha.ne', mul_one, sub_add_cancel] using hu

theorem eval_mixture {Ω : Type*} [Fintype Ω] (w Y : Ω → ℝ)
    {F : ℝ → ℝ} (hc : Continuous F) (t : ℝ) :
    (∑ i, w i * eval t (Y i) F) = ∫ x in (0:ℝ)..1, p w Y t x * F x := by
  have hi (i : Ω) : Continuous (fun x => w i * k t (x-Y i) * F x) :=
    (continuous_const.mul (kc t (Y i))).mul hc
  simp only [p, Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hi i).intervalIntegrable _ _)]
  simp only [mul_assoc, intervalIntegral.integral_const_mul, eval]

theorem eval_limit {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (y : ℝ) : Tendsto (fun t => eval t y F) atTop (𝓝 (F y)) := by
  obtain ⟨C, hC⟩ := bounded_test hc hp
  have h : Tendsto (fun t => ∫ g, F (obs t y g) ∂std)
      atTop (𝓝 (∫ _g, F y ∂std)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun t => (hc.comp (show Continuous (obs t y) by
        unfold obs; fun_prop)).aestronglyMeasurable)
      (.of_forall fun t => ae_of_all _ fun g => hC _)
      (integrable_const _) (ae_of_all _ fun g => ?_)
    have ho : Tendsto (fun t => obs t y g) atTop (𝓝 y) := by
      simpa [obs] using (tendsto_const_nhds (x := y)).add
        (tendsto_exp_neg_atTop_nhds_zero.mul_const g)
    exact (hc.tendsto y).comp ho
  simpa only [test_k hc hp, integral_const, probReal_univ, one_smul, eval] using h

end EntropySubgroups.Circle
