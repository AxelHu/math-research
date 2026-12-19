import PeakFlat.DeficitRootUpper
import Mathlib.Analysis.SpecificLimits.Normed

/-! A single polynomial loss does not alter the lower convolution
root. This matches the explicit width factor of the positive clock. -/
noncomputable section
namespace PeakFlat.PolynomialDeficitRoot
open Filter Topology
open PeakFlat.DeficitRootUpper

theorem root_eventual_lower_div (f : ℕ→ℝ) {c θ : ℝ} (hc : 0<c) (hθ : 0<θ)
    (h : ∀ᶠ n : ℕ in atTop,c*θ^(n+1)/((n+1:ℕ):ℝ)≤f n) :
    ∀ a<θ,∀ᶠ n : ℕ in atTop,a<rootDeficit f n := by
  intro a ha
  let t := (max a 0+θ)/2
  have ht : 0<t := by dsimp [t]; linarith [le_max_right a (0:ℝ)]
  have htθ : t<θ := by dsimp [t]; linarith [max_lt ha hθ]
  have hta : a<t := by dsimp [t]; linarith [le_max_left a (0:ℝ),max_lt ha hθ]
  let s := t/θ
  have hs : 0≤s := div_nonneg ht.le hθ.le
  have hs₁ : s<1 := (div_lt_one hθ).mpr htθ
  have H := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hs hs₁).comp (tendsto_add_atTop_nat 1)
  simp only [pow_one] at H
  have H' : ∀ᶠ n : ℕ in atTop,t^(n+1)≤f n := by
    filter_upwards [H.eventually_lt_const hc,h] with n hn hh
    change ((n+1:ℕ):ℝ)*s^(n+1)<c at hn
    have hN : 0<((n+1:ℕ):ℝ) := by positivity
    have Hmul := mul_le_mul_of_nonneg_right hn.le (pow_nonneg hθ.le (n+1))
    have e : ((n+1:ℕ):ℝ)*s^(n+1)*θ^(n+1)=t^(n+1)*((n+1:ℕ):ℝ) := by
      rw [mul_assoc,←mul_pow,show s*θ=t by unfold s; exact div_mul_cancel₀ _ hθ.ne',mul_comm]
    rw [e] at Hmul
    exact ((le_div_iff₀ hN).mpr Hmul).trans hh
  apply root_eventual_lower f (C:=1) zero_lt_one ht _ a hta
  simpa only [one_mul] using H'

theorem root_exact_from_polynomial_lower (f : ℕ→ℝ) {θ c : ℝ} (hθ : 0<θ) (hc : 0<c)
    (hBound : IsBoundedUnder (·≤·) atTop (rootDeficit f))
    (hUpper : limsup (rootDeficit f) atTop≤θ)
    (hLower : ∀ᶠ n : ℕ in atTop,c*θ^(n+1)/((n+1:ℕ):ℝ)≤f n) :
    Tendsto (rootDeficit f) atTop (𝓝 θ) := by
  exact tendsto_order.mpr ⟨root_eventual_lower_div f hc hθ hLower,
    fun a ha=>eventually_lt_of_limsup_lt (hUpper.trans_lt ha) hBound⟩

#print axioms root_exact_from_polynomial_lower
end PeakFlat.PolynomialDeficitRoot
