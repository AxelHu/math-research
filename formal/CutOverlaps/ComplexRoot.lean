import CutOverlaps.ComplexPowers

/-! Near a nonzero value, divide by that value before taking
a logarithm. The resulting analytic root equals one at the
base point, so the new coordinate has derivative one. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Univalent

variable {n : ℕ} {x : ℂ} {g : ℂ → ℂ}

theorem normalized (smooth : AnalyticAt ℂ g x) (nz : g x ≠ 0) (pos : 0 < n) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v x ∧ v x = 1 ∧
      ∀ᶠ z in 𝓝 x, g x * (v z)^n = g z := by
  let v := fun z => Complex.exp (Complex.log (g z / g x) / (n:ℂ))
  have slit : g x / g x ∈ Complex.slitPlane := by
    rw [div_self nz]
    exact Complex.one_mem_slitPlane
  have smooth_v : AnalyticAt ℂ v x := (((smooth.div_const).clog slit).div_const).cexp
  refine ⟨v,smooth_v,by simp [v,div_self nz],?_⟩
  filter_upwards [smooth.continuousAt.eventually_ne nz] with z hz
  have count : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  unfold v
  rw [←Complex.exp_nat_mul,mul_div_cancel₀ _ count,Complex.exp_log (div_ne_zero hz nz),
    mul_div_cancel₀ _ nz]

theorem coordinate (smooth : AnalyticAt ℂ g x) (nz : g x ≠ 0) (pos : 0 < n) :
    ∃ h : ℂ → ℂ, HasStrictDerivAt h 1 x ∧ h x = 0 ∧
      ∀ᶠ z in 𝓝 x, (z-x)^n * g z = g x * (h z)^n := by
  obtain ⟨v,analytic,one,eq⟩ := normalized smooth nz pos
  let h := fun z => (z-x) * v z
  have diff : HasDerivAt h 1 x := by
    simpa only [h,Pi.mul_def,sub_self,zero_mul,one_mul,one,add_zero] using
      (((hasDerivAt_id' x).sub_const x).mul analytic.hasStrictDerivAt.hasDerivAt)
  have strict : HasStrictDerivAt h 1 x := by
    have a : AnalyticAt ℂ h x := (analyticAt_id.sub analyticAt_const).mul analytic
    rw [←diff.deriv]
    exact a.hasStrictDerivAt
  refine ⟨h,strict,by simp [h],?_⟩
  filter_upwards [eq] with z hz
  unfold h
  rw [mul_pow,mul_left_comm (g x),hz]

end CutOverlaps.Univalent
