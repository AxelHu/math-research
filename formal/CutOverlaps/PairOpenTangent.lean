import CutOverlaps.PairOpenHomotheties

/-! A real homothety maps every ray through its centre back to
the same unoriented line. A relatively closed regular invariant
curve therefore lies on its tangent at that centre. -/

noncomputable section
open Set Filter Function Topology
namespace RealMultipliers

private theorem real_ratio {x y : ℂ} {γ : ℝ → ℂ} {t s b : ℝ}
    (ht : γ t = x) (hs : γ s = x + (b:ℂ)*y) :
    (y / slope γ t s).im = 0 := by
  by_cases zero : y = 0
  · simp [zero]
  rw [slope_def_module,hs,ht,add_sub_cancel_left]
  change (y / ((s-t)⁻¹ • ((b:ℂ)*y))).im = 0
  rw [Complex.real_smul,←mul_assoc,
    ←Complex.ofReal_mul]
  have e (u : ℝ) : y / ((u:ℂ)*y) = ((1/u:ℝ):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_one]
    exact (congrArg (fun t : ℂ => t / ((u:ℂ)*y)) (one_mul y).symm).trans
      (mul_div_mul_right _ _ zero)
  rw [e,Complex.ofReal_im]

theorem tangent_rays {Γ : Set ℂ} {x : ℂ} (reg : RegularCurve Γ) (hx : x ∈ Γ) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ y : ℂ, ∀ a : ℝ, 0 < |a| → |a| < 1 →
      (∀ n : ℕ, x + ((a^n:ℝ):ℂ)*y ∈ Γ) → (d*y).im = 0 := by
  obtain ⟨V,l,r,γ,ρ,op,hv,_,an,nz,img,cont,left⟩ := reg _ hx
  have hit : x ∈ γ '' Ioo l r := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨t,ht,fix⟩ := hit
  refine ⟨(deriv γ t)⁻¹,inv_ne_zero (nz t ht),?_⟩
  intro y a pos small along
  by_cases zero : y = 0
  · simp [zero]
  let z := fun n : ℕ => x + ((a^n:ℝ):ℂ)*y
  have near : Tendsto z atTop (𝓝 x) := by
    have tend := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖a‖ < 1 by rwa [Real.norm_eq_abs])
    simpa only [z,Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp tend).mul_const y).const_add x
  let q := ρ ∘ z
  have eq : ρ x = t := (congrArg ρ fix.symm).trans (left ht)
  have obs : ∀ᶠ n in atTop, γ (q n) = z n := by
    filter_upwards [near.eventually (op.eventually_mem hv)] with n hn
    have h : z n ∈ γ '' Ioo l r := by rw [img]; exact ⟨along n,hn⟩
    obtain ⟨s,hs,e⟩ := h
    exact (congrArg γ ((congrArg ρ e.symm).trans (left hs))).trans e
  have pq : Tendsto q atTop (𝓝[≠] t) := by
    have tend := (cont.continuousAt (op.mem_nhds hv)).tendsto.comp near
    rw [eq] at tend
    refine tendsto_nhdsWithin_iff.mpr ⟨tend,?_⟩
    filter_upwards [obs] with n hn
    intro same
    have bad : z n = x := hn.symm.trans ((congrArg γ same).trans fix)
    have product := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (pow_ne_zero n (abs_pos.mp pos))) zero
    exact product (add_eq_left.mp bad)
  have slopeLimit := (an t ht).differentiableAt.hasDerivAt.tendsto_slope.comp pq
  have limit := (tendsto_const_nhds (x := y)).div slopeLimit (nz _ ht)
  rw [mul_comm,←div_eq_mul_inv]
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp limit)
  apply tendsto_const_nhds.congr'
  exact obs.mono fun n hn => (real_ratio (b := a^n) (y := y) fix hn).symm

end RealMultipliers
