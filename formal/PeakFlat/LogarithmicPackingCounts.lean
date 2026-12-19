import PeakFlat.Rates
import Mathlib.Tactic

/-! The actual floor-rounded center count and fixed-cardinality
threshold selection retain their exact asymptotic slopes. -/
noncomputable section
namespace PeakFlat.LogarithmicPackingCounts
open Real Filter Topology PeakFlat.Rates
private theorem inv_log_limit : Tendsto (fun x : ℝ=>(log x)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem logarithmic_floor_slope (a c : ℝ) (ha : 0<a) :
    Tendsto (fun x : ℝ=>(⌊a*log x+c⌋₊:ℝ)/log x) atTop (𝓝 a) := by
  let y x := a*log x+c
  let n x := ⌊y x⌋₊
  have hY : Tendsto y atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have H := (tendsto_log_atTop.const_mul_atTop ha).eventually_ge_atTop (b-c)
    exact H.mono fun x hx=> by dsimp [y]; linarith
  have hY' : Tendsto (fun x=>y x/log x) atTop (𝓝 a) := by
    have H := (inv_log_limit.const_mul c).const_add a
    rw [mul_zero,add_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hl := (log_pos (one_lt_two.trans_le hx)).ne'
    change a+c*(log x)⁻¹=(a*log x+c)/log x
    field_simp
  have Hminus : Tendsto (fun x=>y x/log x-(log x)⁻¹) atTop (𝓝 a) := by
    simpa only [sub_zero] using hY'.sub inv_log_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hminus hY'
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have H := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (y x)).le
      (log_nonneg (one_le_two.trans hx))
    simpa only [sub_div,one_div,n] using H
  · filter_upwards [eventually_ge_atTop (2:ℝ),hY.eventually_ge_atTop 0] with x hx hy
    exact div_le_div_of_nonneg_right (Nat.floor_le hy) (log_nonneg (one_le_two.trans hx))

theorem rounded_count_with_initial (a c : ℝ) (ha : 0<a) :
    Tendsto (fun x : ℝ=>((⌊a*log x+c⌋₊+1:ℕ):ℝ)/log x) atTop (𝓝 a) := by
  simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using
    (logarithmic_floor_slope a c ha).add inv_log_limit

def centerIndex (s c X : ℝ) : ℕ := ⌊(log X-log (3*c))/log s⌋₊
def subsetLength (t δ X : ℝ) : ℕ := ⌊(δ*log X-log 4)/loss t⌋₊

theorem center_count_slope {s c : ℝ} (hs : 1<s) :
    Tendsto (fun X : ℝ=>((centerIndex s c X+1:ℕ):ℝ)/log X) atTop (𝓝 (1/log s)) := by
  have hpos : 0<1/log s := div_pos zero_lt_one (log_pos hs)
  have H := rounded_count_with_initial (1/log s) (-log (3*c)/log s) hpos
  unfold centerIndex
  have he (X : ℝ) : (1/log s)*log X+(-log (3*c)/log s)=(log X-log (3*c))/log s := by ring
  simpa only [he] using H

theorem subset_count_slope {t δ : ℝ} (ht : 0<t) (ht₁ : t<1) (hδ : 0<δ) :
    Tendsto (fun X : ℝ=>(subsetLength t δ X:ℝ)/log X) atTop (𝓝 (δ/loss t)) := by
  have H := logarithmic_floor_slope (δ/loss t) (-log 4/loss t) (div_pos hδ (loss_pos ht ht₁))
  unfold subsetLength
  have he (X : ℝ) : (δ/loss t)*log X+(-log 4/loss t)=(δ*log X-log 4)/loss t := by ring
  simpa only [he] using H

theorem center_radius_eventually {s c : ℝ} (hs : 1<s) (hc : 0<c) :
    ∀ᶠ X : ℝ in atTop,c*s^(centerIndex s c X)≤X/3 := by
  filter_upwards [eventually_ge_atTop (3*c)] with X hX
  have hX₀ : 0<X := (by positivity : 0<3*c).trans_le hX
  have hlog₀ := log_pos hs
  have hlog := log_le_log (show 0<3*c by positivity) hX
  have hnon : 0≤(log X-log (3*c))/log s := div_nonneg (sub_nonneg.mpr hlog) hlog₀.le
  have H := (le_div_iff₀ hlog₀).mp (Nat.floor_le hnon)
  change (centerIndex s c X:ℝ)*log s≤log X-log (3*c) at H
  nth_rw 1 [←exp_log hc]
  rw [show X/3=exp (log X-log 3) by rw [exp_sub,exp_log hX₀,exp_log (by norm_num : (0:ℝ)<3)],
    ←rpow_natCast,rpow_def_of_pos (zero_lt_one.trans hs),←exp_add]
  apply exp_le_exp.mpr
  rw [log_mul (by norm_num : (3:ℝ)≠0) hc.ne'] at H
  linarith only [H]

theorem subset_peak_eventually {t δ : ℝ} (ht : 0<t) (ht₁ : t<1) (hδ : 0<δ) :
    ∀ᶠ X : ℝ in atTop,4*X^(-δ)≤t^(subsetLength t δ X) := by
  have hlog := loss_pos ht ht₁
  have hY : Tendsto (fun X : ℝ=>δ*log X-log 4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact ((tendsto_log_atTop.const_mul_atTop hδ).eventually_ge_atTop (b+log 4)).mono
      (fun X h=>by linarith)
  filter_upwards [eventually_ge_atTop (2:ℝ),hY.eventually_ge_atTop 0] with X hX hY₀
  have hX₀ : 0<X := by linarith
  have H := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg hY₀ hlog.le))
  change (subsetLength t δ X:ℝ)*loss t≤δ*log X-log 4 at H
  rw [←exp_log (by norm_num : (0:ℝ)<4),rpow_def_of_pos hX₀,←rpow_natCast,
    rpow_def_of_pos ht,←exp_add]
  apply exp_le_exp.mpr
  dsimp [loss] at H
  linarith only [H]

#print axioms center_radius_eventually
#print axioms subset_peak_eventually
end PeakFlat.LogarithmicPackingCounts
