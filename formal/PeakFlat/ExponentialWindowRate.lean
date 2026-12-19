import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The fixed derivative orders produce only a polynomial loss. Any
strictly larger exponential rate absorbs it uniformly at large sizes. -/
noncomputable section
namespace PeakFlat.ExponentialWindowRate
open Filter Real Topology

theorem eventual_polynomial_absorbed_by_exponential (C n : ℝ) {b t₀ t : ℝ}
    (hb : 0<b) (ht₀ : 0<t₀) (htt : t₀<t) :
    ∀ᶠ m : ℝ in atTop, C*m^n*t₀^(b*m)≤t^(b*m) := by
  have ht : 0<t := ht₀.trans htt
  have hQ : 0<b*(Real.log t-Real.log t₀) :=
    mul_pos hb (sub_pos.mpr (Real.strictMonoOn_log ht₀ ht htt))
  let d := b*(Real.log t-Real.log t₀)
  have h0 : Tendsto (fun x : ℝ=>C*(x^n*Real.exp (-d*x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n d hQ).const_mul C
  filter_upwards [h0.eventually_lt_const (zero_lt_one : (0:ℝ)<1)] with m hm
  have he :
      Real.exp (-d*m)=t₀^(b*m)/t^(b*m) := by
    rw [Real.rpow_def_of_pos ht₀,Real.rpow_def_of_pos ht,←Real.exp_sub]
    congr 1
    dsimp [d]
    ring
  rw [he,←mul_div_assoc,←mul_div_assoc] at hm
  simpa only [one_mul,mul_assoc] using
    (le_of_lt ((div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mp hm))

#print axioms eventual_polynomial_absorbed_by_exponential
end PeakFlat.ExponentialWindowRate
