import RealMultipliers.Core

/-! A second derivative either selects a line or vanishes identically. -/
noncomputable section
open Filter Set Topology Function

namespace RealMultipliers.Normalized

variable {U : Set ℂ} {S : Set (ℂ → ℂ)} {a : ℝ}
variable (H : Normalized U S a)
include H

/-- Every point of the forward orbit is an accumulation point of the orbit. -/
theorem accumulates {z : ℂ} (hz : z ∈ orbit S) :
    ∃ᶠ x in 𝓝[≠] z, x ∈ orbit S := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨b, hb, hne⟩ := H.moves
  have ho : b 0 ∈ orbit S := ⟨b, hb, rfl⟩
  have ht := H.contracted hne
  have ht' : Tendsto (fun n : ℕ => w ((a : ℂ) ^ n * b 0)) atTop (𝓝[≠] (w 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(H.hol hw 0 H.zero).continuousAt.tendsto.comp
      (ht.mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [tendsto_nhdsWithin_iff.mp ht |>.2] with n hn
    exact fun he => hn (H.inj hw (H.orbit_subset (H.scaled_orbit ho n)) H.zero he)
  exact ht'.frequently (Eventually.of_forall fun n =>
    H.preserves hw (H.scaled_orbit ho n)).frequently

/-- Take a directional difference quotient along the real contraction sequence. -/
theorem selects_line {v : ℂ → ℂ} (hv : v ∈ S) {z : ℂ} (hz : z ∈ orbit S) :
    (deriv (deriv v) 0 * z).im = 0 := by
  by_cases h : z = 0
  · simp [h]
  have ht := H.contracted h
  have hd := (H.hol hv 0 H.zero).deriv.differentiableAt.hasDerivAt
  have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht).mul_const z
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
  refine tendsto_const_nhds.congr (fun n => ?_)
  have ha : (a : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast H.ne)
  have he : ((a : ℂ) ^ n * z)⁻¹ * (deriv v ((a : ℂ) ^ n * z) - deriv v 0) * z =
      ((a : ℂ) ^ n)⁻¹ * (deriv v ((a : ℂ) ^ n * z) - deriv v 0) := by field_simp
  simp only [comp_apply, zero_add, smul_eq_mul, he]
  have hr := H.real_orbit hv (H.scaled_orbit hz n)
  rw [Complex.mul_im, Complex.sub_im, hr, H.real_zero hv, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.ofReal_im, sub_zero, zero_mul, mul_zero, add_zero]

theorem second_comp {g w : ℂ → ℂ} (hg : g ∈ S) (hw : w ∈ S) :
    deriv (deriv (g ∘ w)) 0 =
      deriv (deriv g) (w 0) * deriv w 0 * deriv w 0 + deriv g (w 0) * deriv (deriv w) 0 := by
  have he : deriv (g ∘ w) =ᶠ[𝓝 0] (deriv g ∘ w) * deriv w := by
    filter_upwards [H.op.eventually_mem H.zero] with x hx
    exact ((H.hol hg _ (H.maps hw hx)).differentiableAt.hasDerivAt.comp x
      (H.hol hw _ hx).differentiableAt.hasDerivAt).deriv
  have h₁ := (H.hol hg _ (H.maps hw H.zero)).deriv.differentiableAt.hasDerivAt
  have h₂ := (H.hol hw _ H.zero).differentiableAt.hasDerivAt
  have h₃ := (H.hol hw _ H.zero).deriv.differentiableAt.hasDerivAt
  exact he.deriv_eq.trans (((h₁.comp 0 h₂).mul h₃).deriv)

theorem affine_of_flat (h : ∀ v ∈ S, deriv (deriv v) 0 = 0)
    {g : ℂ → ℂ} (hg : g ∈ S) : HomotheticOn U g := by
  have hzero : EqOn (deriv (deriv g)) 0 U := by
    apply (H.hol hg).deriv.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero
      H.conn H.zero
    apply (H.accumulates H.zero_mem).mono
    rintro _ ⟨w, hw, rfl⟩
    have hh := h _ (H.comp hg hw)
    rw [H.second_comp hg hw, h w hw, mul_zero, add_zero] at hh
    simpa [H.reg hw H.zero] using hh
  have he : ∀ z ∈ U, deriv g z = deriv g 0 :=
    fun _ hz => H.op.is_const_of_deriv_eq_zero H.conn
      (H.hol hg).deriv.differentiableOn hzero hz H.zero
  let F : ℂ → ℂ := fun z => g z - deriv g 0 * z
  have hF : ∀ z ∈ U, HasDerivAt F 0 z := by
    intro z hz
    have hd := (H.hol hg z hz).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul (deriv g 0))
    simpa [F, he _ hz] using hd
  have hreal := ofReal_re_of_im (H.real_zero hg)
  refine ⟨(deriv g 0).re, fun h0 => H.reg hg H.zero
    (hreal.symm.trans (by simp [h0])), g 0, ?_⟩
  intro z hz
  have hconst := H.op.is_const_of_deriv_eq_zero H.conn
    (show DifferentiableOn ℂ F U from fun t ht =>
      (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv) hz H.zero
  rw [hreal, add_comm, ← sub_eq_iff_eq_add]
  simpa [F] using hconst

theorem affine_or_line :
    (∀ g ∈ S, HomotheticOn U g) ∨
      ∃ d : ℂ, d ≠ 0 ∧ ∀ z ∈ orbit S, (d * z).im = 0 := by
  by_cases h : ∀ v ∈ S, deriv (deriv v) 0 = 0
  · exact Or.inl (fun _ => H.affine_of_flat h)
  push Not at h
  obtain ⟨v, hv, hne⟩ := h
  exact Or.inr ⟨_, hne, fun _ => H.selects_line hv⟩

end RealMultipliers.Normalized
