import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A uniform displacement estimate with polynomially vanishing
calendar errors becomes arbitrarily strong at large integer scales. -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementLargeScale
open Filter Topology
open scoped Classical

theorem logarithmic_displacement_error_limit (A c A' c' D γ a ρ : ℝ) (hc : 0<c) (hc' : 0<c') :
    Tendsto (fun n : ℕ=>let r := Real.log (n:ℝ)
      let ε := A*Real.exp (-c*r)
      let ε' := A'*Real.exp (-c'*r)
      ε+ε'+(4/ρ)*(γ+a/r+D*ε)) atTop (𝓝 ((4/ρ)*γ)) := by
  let r (n : ℕ) := Real.log (n:ℝ)
  have hr : Tendsto r atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE (c₀ : ℝ) (hc₀ : 0<c₀) :
      Tendsto (fun n : ℕ=>Real.exp (-c₀*r n)) atTop (𝓝 0) := by
    have hT : Tendsto (fun n=>c₀*r n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hc₀).mpr hr
    simpa only [neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hT
  have hA : Tendsto (fun n=>A*Real.exp (-c*r n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (hE c hc)
  have hA' : Tendsto (fun n=>A'*Real.exp (-c'*r n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (hE c' hc')
  have hL : Tendsto (fun n=>a/r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have hD : Tendsto (fun n=>D*(A*Real.exp (-c*r n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hA
  simpa only [add_zero,zero_add] using
    (hA.add hA').add (tendsto_const_nhds.mul ((tendsto_const_nhds.add hL).add hD))

theorem eventually_displacement_scale
    (A c A' c' D γ a ρ η L₀ L₁ : ℝ)
    (hc : 0<c) (hc' : 0<c') (hρ : 0<ρ) (hγD : γ<D)
    (hCut : (4/ρ)*γ<η) :
    ∀ᶠ n : ℕ in atTop,1<n ∧
      let r := Real.log (n:ℝ)
      let ε := A*Real.exp (-c*r)
      let ε' := A'*Real.exp (-c'*r)
      0≤(D-γ)*r-L₀ ∧ L₁≤(ρ/8)*r ∧ (n:ℝ)⁻¹≤ρ/8 ∧
        ε+ε'+(4/ρ)*(γ+a/r+D*ε)≤η := by
  let r (n : ℕ) := Real.log (n:ℝ)
  have hr : Tendsto r atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL₀ : ∀ᶠ n in atTop,L₀≤(D-γ)*r n :=
    ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hγD)).mpr hr).eventually_ge_atTop _
  have h₈ : 0<ρ/8 := by positivity
  have hL₁ : ∀ᶠ n in atTop,L₁≤(ρ/8)*r n :=
    ((tendsto_const_mul_atTop_of_pos h₈).mpr hr).eventually_ge_atTop _
  have hI : ∀ᶠ n : ℕ in atTop,(n:ℝ)⁻¹<ρ/8 :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds h₈)
  have hError := (logarithmic_displacement_error_limit A c A' c' D γ a ρ hc hc').eventually (gt_mem_nhds hCut)
  filter_upwards [eventually_gt_atTop (1:ℕ),hL₀,hL₁,hI,hError] with n hn h₀ h₁ hi he
  exact ⟨hn,sub_nonneg.mpr h₀,h₁,hi.le,he.le⟩

theorem eventually_displacement_scale_all_rates
    (A c A' c' D γ a ρ η L₁ : ℝ)
    (hc : 0<c) (hc' : 0<c') (hρ : 0<ρ)
    (hCut : (4/ρ)*γ<η) :
    ∀ᶠ n : ℕ in atTop,1<n ∧
      let r := Real.log (n:ℝ)
      let ε := A*Real.exp (-c*r)
      let ε' := A'*Real.exp (-c'*r)
      L₁≤(ρ/8)*r ∧ (n:ℝ)⁻¹≤ρ/8 ∧
        ε+ε'+(4/ρ)*(γ+a/r+D*ε)≤η := by
  let r (n : ℕ) := Real.log (n:ℝ)
  have hr : Tendsto r atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₈ : 0<ρ/8 := by positivity
  have hL₁ : ∀ᶠ n in atTop,L₁≤(ρ/8)*r n :=
    ((tendsto_const_mul_atTop_of_pos h₈).mpr hr).eventually_ge_atTop _
  have hI : ∀ᶠ n : ℕ in atTop,(n:ℝ)⁻¹<ρ/8 :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds h₈)
  have hError := (logarithmic_displacement_error_limit A c A' c' D γ a ρ hc hc').eventually (gt_mem_nhds hCut)
  filter_upwards [eventually_gt_atTop (1:ℕ),hL₁,hI,hError] with n hn h₁ hi he
  exact ⟨hn,h₁,hi.le,he.le⟩

end MultiplicativeConvolutions.DisplacementLargeScale
