import PowerRecovery.Moments

/-! Finite probability mixtures, their actual integrals, and the
test-function lower bound for the L1 distance. -/

noncomputable section
namespace PowerRecovery

open Finset MeasureTheory

variable {n : ℕ}

def blend (v : ℕ) (m : Fin n → ℕ) (q : ℝ) (p : Fin n → ℝ) (y : ℝ) : ℝ :=
  q * component v y + ∑ j, p j * component (m j) y

def IsMix (f : ℝ → ℝ) : Prop :=
  ∃ (k v : ℕ) (m : Fin k → ℕ) (q : ℝ) (p : Fin k → ℝ),
    0 ≤ q ∧ (∀ i, 0 ≤ p i) ∧ q + ∑ i, p i = 1 ∧ f = blend v m q p

def dist (f g : ℝ → ℝ) : ℝ := ∫ y in (0 : ℝ)..1, |f y-g y|

theorem blend_continuous (v : ℕ) (m : Fin n → ℕ) (q : ℝ) (p : Fin n → ℝ) :
    Continuous (blend v m q p) := by
  exact (continuous_const.mul (component_continuous v)).add
    (continuous_finset_sum _ fun i _ => continuous_const.mul (component_continuous (m i)))

theorem weighted_continuous (c : ℝ) (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Continuous (fun y : ℝ => c * (y^z * component m y)) :=
  continuous_const.mul ((Real.continuous_rpow_const hz).mul (component_continuous m))

theorem blend_response (v : ℕ) (m : Fin n → ℕ) (q : ℝ) (p : Fin n → ℝ)
    {z : ℝ} (hz : 0 ≤ z) :
    (1+z) * moment z (blend v m q p) =
      q * response (param v) z + ∑ i, p i * response (param (m i)) z := by
  let H (i : Fin n) (y : ℝ) := p i * (y^z * component (m i) y)
  have hh (i : Fin n) : Continuous (H i) := weighted_continuous _ _ hz
  have he : moment z (blend v m q p) =
      ∫ y in (0 : ℝ)..1, q * (y^z * component v y) + ∑ i, H i y := by
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [blend, H]
    rw [mul_add, mul_left_comm _ q, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he, intervalIntegral.integral_add ((weighted_continuous q v hz).intervalIntegrable _ _)
    ((continuous_finset_sum univ fun i _ => hh i).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (f := H) (fun i _ => (hh i).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, mul_add, mul_sum, mul_left_comm _ q]
  congr 1
  · exact congrArg (q * ·) (response_moment _ hz)
  · apply sum_congr rfl
    intro i _
    unfold H
    rw [intervalIntegral.integral_const_mul, mul_left_comm _ (p i)]
    exact congrArg (p i * ·) (response_moment _ hz)

theorem moment_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {z : ℝ} (hz : 0 ≤ z) : |moment z f - moment z g| ≤ dist f g := by
  have hc := Real.continuous_rpow_const hz
  have hp : Continuous (fun y : ℝ => y^z * f y) := hc.mul hf
  have hq : Continuous (fun y : ℝ => y^z * g y) := hc.mul hg
  unfold moment dist
  rw [← intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hp.sub hq).abs.intervalIntegrable _ _) ((hf.sub hg).abs.intervalIntegrable _ _)
  intro y hy
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.1 z)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hy.1 hy.2 hz)

end PowerRecovery
