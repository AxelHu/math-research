import ConditionalPowers.ActualSampling
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The polynomial exterior smooth-kernel bound is integrable, and
its tail is smaller than any prescribed power. -/
noncomputable section
namespace ConditionalPowers.RapidTail

open MeasureTheory Set Metric
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def tailBase (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : ℝ≥0∞ :=
  ∫⁻ y : V, ENNReal.ofReal (((1+‖y‖)^(Module.finrank ℝ V+1))⁻¹)

theorem tailBase_finite : tailBase V < ∞ := by
  have h : Integrable (fun x : V => (1+‖x‖) ^ (-((Module.finrank ℝ V : ℝ)+1))) :=
    integrable_one_add_norm (μ := (volume : Measure V)) (by linarith)
  have eq (x : V) :
      (1+‖x‖) ^ (-((Module.finrank ℝ V : ℝ)+1)) =
        ((1+‖x‖)^(Module.finrank ℝ V+1))⁻¹ := by
    rw [Real.rpow_neg (by positivity),← Nat.cast_succ,Real.rpow_natCast]
  have h' : Integrable (fun x : V => ((1+‖x‖)^(Module.finrank ℝ V+1))⁻¹) := by
    simpa only [eq] using h
  unfold tailBase
  rw [← lintegral_enorm_of_nonneg (fun _ => by positivity)]
  exact h'.hasFiniteIntegral

theorem polynomial_tail {R : ℝ} (hR : 0≤R) (k : ℕ) :
    (∫⁻ y in (closedBall (0:V) R)ᶜ,
      ENNReal.ofReal (((1+‖y‖)^(Module.finrank ℝ V+1+k))⁻¹)) ≤
      ENNReal.ofReal (((1+R)^k)⁻¹) * tailBase V := by
  let S := (closedBall (0:V) R)ᶜ
  let P := Module.finrank ℝ V+1
  let F (y : V) := ENNReal.ofReal (((1+‖y‖)^P)⁻¹)
  let A := ENNReal.ofReal (((1+R)^k)⁻¹)
  have hF : Measurable F := by unfold F; fun_prop
  change (∫⁻ y in S, ENNReal.ofReal (((1+‖y‖)^(P+k))⁻¹)) ≤ A*(∫⁻ y,F y)
  calc
    _ ≤ ∫⁻ y in S, A*F y := by
      apply setLIntegral_mono' isClosed_closedBall.measurableSet.compl
      intro y hy
      have hh : R < ‖y‖ := lt_of_not_ge fun he => hy
        (mem_closedBall.mpr (by simpa only [dist_zero_right] using he))
      have he : (1+R)^k ≤ (1+‖y‖)^k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      unfold A F
      rw [← ENNReal.ofReal_mul (by positivity),pow_add,mul_inv]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr he
    _ = A*(∫⁻ y in S, F y) := lintegral_const_mul _ hF
    _ ≤ _ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end ConditionalPowers.RapidTail
