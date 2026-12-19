import PeakFlat.Packing
import PeakFlat.Rates
import Mathlib.Tactic

/-! Convert the actual binomial packing count and polynomial
thickening loss to the lower log-volume exponent. -/
noncomputable section
namespace PeakFlat.BinomialSpectrumAsymptotic
open Filter Topology Real

theorem binomial_thickening_lower_log
    (V : ℝ→ℝ) (N k : ℝ→ℕ) {C b a D : ℝ}
    (hC : 0<C) (ha : 0<a) (hb : 0<b)
    (hN : Tendsto (fun x : ℝ=>(N x:ℝ)/log x) atTop (𝓝 b))
    (hk : Tendsto (fun x : ℝ=>(k x:ℝ)/log x) atTop (𝓝 a))
    (hNK : ∀ᶠ x : ℝ in atTop,0<k x ∧ k x≤N x)
    (hLower : ∀ᶠ x : ℝ in atTop,
      C*x^(-D)*(Nat.choose (N x) (k x):ℝ)≤V x) :
    ∀ p<a*log (b/a)-D,∀ᶠ x : ℝ in atTop,p≤log (V x)/log x := by
  have hInv : Tendsto (fun x : ℝ=>(log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hConst : Tendsto (fun x : ℝ=>log C/log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (log C)
  have hRatio : Tendsto (fun x : ℝ=>(N x:ℝ)/(k x:ℝ)) atTop (𝓝 (b/a)) := by
    apply (hN.div hk ha.ne').congr'
    filter_upwards [eventually_ge_atTop (2:ℝ),hNK] with x hx hnk
    exact div_div_div_cancel_right₀ (log_pos (one_lt_two.trans_le hx)).ne' _ _
  have hLoss : Tendsto (fun x : ℝ=>log C/log x-D+
      (k x:ℝ)/log x*log ((N x:ℝ)/(k x:ℝ))) atTop (𝓝 (a*log (b/a)-D)) := by
    have hBase := (hConst.sub_const D).add
      (hk.mul (hRatio.log (div_pos hb ha).ne'))
    simpa [add_comm,sub_eq_add_neg] using hBase
  intro p hp
  filter_upwards [eventually_ge_atTop (2:ℝ),hNK,hLower,hLoss.eventually_const_lt hp]
    with x hx hn hxV hp'
  have hT := one_lt_two.trans_le hx
  have hT₀ := zero_lt_one.trans hT
  have hlogT := log_pos hT
  have hk₀ : 0<(k x:ℝ) := Nat.cast_pos.mpr hn.1
  have hN₀ : 0<(N x:ℝ) := Nat.cast_pos.mpr (hn.1.trans_le hn.2)
  have hRatio₀ := div_pos hN₀ hk₀
  have hLower' : C*x^(-D)*((N x:ℝ)/(k x:ℝ))^(k x)≤V x := by
    refine (mul_le_mul_of_nonneg_left (PeakFlat.Packing.ratio_pow_le_choose hn.2) ?_).trans hxV
    positivity
  have H := log_le_log (by positivity : 0<C*x^(-D)*((N x:ℝ)/(k x:ℝ))^(k x)) hLower'
  rw [log_mul (by positivity) (pow_ne_zero _ hRatio₀.ne'),log_mul hC.ne' (rpow_pos_of_pos hT₀ _).ne',
    log_rpow hT₀,log_pow] at H
  have HH := div_le_div_of_nonneg_right H hlogT.le
  have e : (log C+(-D)*log x+(k x:ℝ)*log ((N x:ℝ)/(k x:ℝ)))/log x =
      log C/log x-D+(k x:ℝ)/log x*log ((N x:ℝ)/(k x:ℝ)) := by
    field_simp
    ring
  rw [e] at HH
  exact hp'.le.trans HH

#print axioms binomial_thickening_lower_log
end PeakFlat.BinomialSpectrumAsymptotic
