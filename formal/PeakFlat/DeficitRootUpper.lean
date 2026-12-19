import PeakFlat.Rates

/-! Passing from eventual exponential dimension-deficit bounds to
the exact upper mth-root rate. At zero limiting peak, the matching
lower bound is simply nonnegativity. -/
noncomputable section
namespace PeakFlat.DeficitRootUpper
open Filter Topology Set

def rootDeficit (f : ℕ→ℝ) (n : ℕ) := (f n)^(((n+1:ℕ):ℝ)⁻¹)

theorem root_eventual_upper (f : ℕ→ℝ) (hf : ∀ n,0≤f n) {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1)
    (hBound : ∀ t,θ<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,f n≤C*t^(n+1)) :
    ∀ z>θ,∀ᶠ n : ℕ in atTop,rootDeficit f n<z := by
  intro z hz
  let t := (θ+min z 1)/2
  have ht₀ : θ<t := by dsimp [t]; linarith [lt_min hz hθ₁]
  have ht₁ : t<1 := by dsimp [t]; linarith [min_le_right z (1:ℝ)]
  have htZ : t<z := by dsimp [t]; linarith [min_le_left z (1:ℝ)]
  have ht := hθ.trans_lt ht₀
  obtain ⟨C,hC,H⟩ := hBound t ht₀ ht₁
  have hN : Tendsto (fun n : ℕ=>((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hInv := tendsto_inv_atTop_zero.comp hN
  have hCpow : Tendsto (fun n : ℕ=>C^(((n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 1) := by
    have H := (Real.continuous_exp.continuousAt (x:=0)).tendsto.comp (by
      simpa only [mul_zero] using hInv.const_mul (Real.log C))
    simpa only [Real.rpow_def_of_pos hC,Function.comp_apply,Real.exp_zero] using H
  have hT : Tendsto (fun n : ℕ=>C^(((n+1:ℕ):ℝ)⁻¹)*t) atTop (𝓝 t) := by
    simpa only [one_mul] using hCpow.mul_const t
  filter_upwards [H,hT.eventually_lt_const htZ] with n hn hz'
  have hN₀ : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have H := Real.rpow_le_rpow (hf n) hn (inv_nonneg.mpr hN₀.le)
  rw [Real.mul_rpow hC.le (pow_nonneg ht.le _),←Real.rpow_natCast t,
    ←Real.rpow_mul ht.le,mul_inv_cancel₀ hN₀.ne',Real.rpow_one] at H
  exact H.trans_lt hz'

theorem root_limsup_upper (f : ℕ→ℝ) (hf : ∀ n,0≤f n) {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1)
    (hBound : ∀ t,θ<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,f n≤C*t^(n+1)) :
    limsup (rootDeficit f) atTop≤θ := by
  have H := root_eventual_upper f hf hθ hθ₁ hBound
  apply (limsup_le_iff' (isCoboundedUnder_le_of_le atTop (fun n=>Real.rpow_nonneg (hf n) _))
    ⟨θ+1,eventually_map.mpr ((H (θ+1) (by linarith)).mono (fun _ h=>h.le))⟩).mpr
  exact fun q hq=>(H q hq).mono (fun _ h=>h.le)

theorem root_tends_zero (f : ℕ→ℝ) (hf : ∀ n,0≤f n)
    (hBound : ∀ t,0<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,f n≤C*t^(n+1)) :
    Tendsto (rootDeficit f) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,root_eventual_upper f hf le_rfl zero_lt_one hBound⟩
  exact fun z hz=>Eventually.of_forall (fun n=>hz.trans_le (Real.rpow_nonneg (hf n) _))

theorem root_eventual_lower (f : ℕ→ℝ) {C θ : ℝ} (hC : 0<C) (hθ : 0<θ)
    (h : ∀ᶠ n : ℕ in atTop,C*θ^(n+1)≤f n) :
    ∀ q<θ,∀ᶠ n : ℕ in atTop,q<rootDeficit f n := by
  intro q hq
  have hN : Tendsto (fun n : ℕ=>((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hInv := tendsto_inv_atTop_zero.comp hN
  have hCpow : Tendsto (fun n : ℕ=>C^(((n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 1) := by
    have H := (Real.continuous_exp.continuousAt (x:=0)).tendsto.comp (by
      simpa only [mul_zero] using hInv.const_mul (Real.log C))
    simpa only [Real.rpow_def_of_pos hC,Function.comp_apply,Real.exp_zero] using H
  have H : Tendsto (fun n : ℕ=>C^(((n+1:ℕ):ℝ)⁻¹)*θ) atTop (𝓝 θ) := by
    simpa only [one_mul] using hCpow.mul_const θ
  filter_upwards [h,H.eventually_const_lt hq] with n hn hq'
  have hN₀ : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have H := Real.rpow_le_rpow (mul_nonneg hC.le (pow_nonneg hθ.le _)) hn (inv_nonneg.mpr hN₀.le)
  rw [Real.mul_rpow hC.le (pow_nonneg hθ.le _),←Real.rpow_natCast θ,
    ←Real.rpow_mul hθ.le,mul_inv_cancel₀ hN₀.ne',Real.rpow_one] at H
  exact hq'.trans_le H

#print axioms root_limsup_upper
#print axioms root_tends_zero
end PeakFlat.DeficitRootUpper
