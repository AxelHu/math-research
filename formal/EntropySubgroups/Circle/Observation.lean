import EntropySubgroups.Circle.Periodize
import EntropySubgroups.Heat.Series

/-! Transfer of bounded tests to the circle, with and without the noise weight. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

def obs (t y g : ℝ) : ℝ := y + exp (-t)*g

theorem obs_test {F : ℝ → ℝ} (hp : Function.Periodic F 1) (t y x : ℝ) (n : ℤ) :
    F (obs t y (exp t * (x + n - y))) = F x := by
  have h : obs t y (exp t * (x + n - y)) = x + n := by
    rw [obs, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
    ring
  rw [h]
  simpa using hp.int_mul n x

theorem test_k {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (t y : ℝ) :
    (∫ g, F (obs t y g) ∂std) = ∫ x in (0:ℝ)..1, k t (x-y) * F x := by
  have h := test_mem hc hp (g := obs t y) (by unfold obs; fun_prop)
  rw [normal_to_line (h.integrable (by norm_num)) t y]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [k, obs_test hp, ← tsum_mul_right]
  exact tsum_congr fun n => by rw [show x + n - y = x - y + n by ring]

theorem test_k₁ {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (t y : ℝ) :
    (∫ g, F (obs t y g) * (-g) ∂std) = ∫ x in (0:ℝ)..1, k₁ t (x-y) * F x := by
  have h := test_mem hc hp (g := obs t y) (by unfold obs; fun_prop)
  rw [normal_to_line (F := fun g => F (obs t y g) * (-g)) (h.integrable_mul std_mem.neg) t y]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [k₁, obs_test hp, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [show x + n - y = x - y + n by ring]
  ring

theorem integral_k (t y : ℝ) : (∫ x in (0:ℝ)..1, k t (x-y)) = 1 := by
  simpa using (test_k (F := fun _ => 1) continuous_const (fun _ => rfl) t y).symm

variable {Ω : Type*} [Fintype Ω]

theorem test_p (w Y : Ω → ℝ) {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F 1) (t : ℝ) :
    (∑ i, w i * ∫ g, F (obs t (Y i) g) ∂std) =
      ∫ x in (0:ℝ)..1, p w Y t x * F x := by
  have hm (i : Ω) : Continuous (fun x => w i * k t (x-Y i) * F x) :=
    (continuous_const.mul ((k_continuous t).comp (continuous_id.sub continuous_const))).mul hc
  simp only [p, Finset.sum_mul, test_k hc hp]
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hm i).intervalIntegrable _ _)]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

theorem test_p₁ (w Y : Ω → ℝ) {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F 1) (t : ℝ) :
    (∑ i, w i * ∫ g, F (obs t (Y i) g) * (-g) ∂std) =
      ∫ x in (0:ℝ)..1, p₁ w Y t x * F x := by
  have hm (i : Ω) : Continuous (fun x => w i * k₁ t (x-Y i) * F x) :=
    (continuous_const.mul ((k₁_continuous t).comp (continuous_id.sub continuous_const))).mul hc
  simp only [p₁, Finset.sum_mul, test_k₁ hc hp]
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hm i).intervalIntegrable _ _)]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

theorem integral_p (w Y : Ω → ℝ) (hs : ∑ i, w i = 1) (t : ℝ) :
    (∫ x in (0:ℝ)..1, p w Y t x) = 1 := by
  simpa [hs] using (test_p w Y (F := fun _ => 1) continuous_const (fun _ => rfl) t).symm

end EntropySubgroups.Circle
