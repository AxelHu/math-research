import ConditionalPowers.GPCountHausdorff
import ConditionalPowers.GPCountOscillation

/-! Exact exponential growth from local Hausdorff dimension and a
finite upper normalized count. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountRate

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountHausdorff GPCountOscillation

variable {v : Circle} {y : ℝ} {U : Set ℂ}

theorem bounded (finite : high v y U < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (count v y U n : ℝ) < C * (169/125 : ℝ)^n := by
  let C := (high v y U).toReal + 1
  have pos : 0 < C := by unfold C; positivity
  have h : high v y U < ENNReal.ofReal C :=
    (ENNReal.lt_ofReal_iff_toReal_lt finite.ne).mpr (lt_add_one _)
  refine ⟨C,pos,?_⟩
  filter_upwards [eventually_lt_of_limsup_lt h] with n hn
  rw [real_form] at hn
  exact (div_lt_iff₀ (by positivity)).mp ((ENNReal.ofReal_lt_ofReal_iff pos).mp hn)

theorem growth (dim : dimH (slice v y ∩ U) = ENNReal.ofReal (exponent-1))
    (finite : high v y U < ∞) :
    Tendsto (fun n : ℕ => Real.log (count v y U n) / n) atTop
      (𝓝 (Real.log (169/125))) := by
  have p : 0 < exponent-1 := sub_pos.mpr OriginalGPDarkLaw.big
  have h125 := Real.log_pos (by norm_num : (1 : ℝ) < 125)
  have eq : Real.log (169/125) = (exponent-1) * Real.log 125 := by
    rw [← critical_scale,Real.log_rpow (by norm_num : (0 : ℝ) < 125)]
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have h : max 0 (b / Real.log 125) < exponent-1 :=
      max_lt p ((div_lt_iff₀ h125).mpr (hb.trans_eq eq))
    obtain ⟨a,ha,lt⟩ := exists_between h
    obtain ⟨pos,ha'⟩ := max_lt_iff.mp ha
    have comp := (div_lt_iff₀ h125).mp ha'
    filter_upwards [GPCountHausdorff.lower dim pos lt,eventually_gt_atTop 0] with n hn hp
    have pn : 0 < (n : ℝ) := by exact_mod_cast hp
    have hl := Real.log_lt_log (by positivity) hn
    rw [Real.log_pow,Real.log_rpow (by norm_num : (0 : ℝ) < 125)] at hl
    rw [lt_div_iff₀ pn,mul_comm b]
    exact (mul_lt_mul_of_pos_left comp pn).trans hl
  intro b hb
  obtain ⟨C,pc,upper⟩ := bounded finite
  have err : Tendsto (fun n : ℕ => Real.log C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => Real.log C / (n:ℝ) + Real.log (169/125)) atTop
      (𝓝 (Real.log (169/125))) := by simpa only [zero_add] using err.add_const (Real.log (169/125))
  obtain ⟨a,pos,lt⟩ := exists_between p
  filter_upwards [upper,GPCountHausdorff.lower dim pos lt,lim.eventually (gt_mem_nhds hb),
    eventually_gt_atTop 0] with n hu hl h hp
  have pn : 0 < (n : ℝ) := by exact_mod_cast hp
  have logs := Real.log_lt_log ((by positivity : 0 < ((125 : ℝ)^a)^n).trans hl) hu
  rw [Real.log_mul pc.ne' (by positivity),Real.log_pow] at logs
  have cmp := div_lt_div_of_pos_right logs pn
  rw [add_div,mul_div_cancel_left₀ _ pn.ne'] at cmp
  exact cmp.trans h

end ConditionalPowers.GPCountRate
