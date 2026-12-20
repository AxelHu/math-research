import HolomorphicOverlaps.PlaneOriginal

/-!
# Uniqueness of the coordinate up to a complex scalar

No injectivity is assumed for the second solution of Schroeder's
equation. The equality of scaled secants uses no division by the
distance from the orbit to the center.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {Ω K : Set ℂ} {o μ x : ℂ} {F G H : ℂ → ℂ}

lemma Regular.approaches (h : Regular Ω F) (hd : IsOpen Ω) (hc : IsPreconnected Ω)
    (hk : IsCompact K) (hs : K ⊆ Ω) (hm : MapsTo F Ω K)
    (ho : o ∈ Ω) (hf : F o = o) (hx : x ∈ Ω) :
    Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 o) := by
  have hl := fixed_deriv_lt_one hd h.analytic hk hs hm ho hf
  obtain ⟨r, hr, _, ρ, ha⟩ := h.small_ball hd ho hf rfl hl
  obtain ⟨n, hn⟩ := h.enters hd hc (hk.isBounded.subset hm.image_subset) ho hr ha x hx
  apply (tendsto_add_atTop_iff_nat n).mp
  simpa only [iterate_add_apply] using ha.approaches hn

lemma coordinate_orbit (hm : MapsTo F Ω Ω) (hx : x ∈ Ω)
    (he : ∀ z ∈ Ω, H (F z) = μ * H z) (n : ℕ) :
    H (F^[n] x) = μ ^ n * H x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', he _ (hm.iterate n hx), ih, pow_succ', mul_assoc]

theorem Linearizer.proportional (g : Linearizer Ω F G o μ) (h₁ : deriv G o = 1)
    (hm : MapsTo F Ω Ω) (hμ : μ ≠ 0) (ha : AnalyticOnNhd ℂ H Ω) (hz : H o = 0)
    (he : ∀ z ∈ Ω, H (F z) = μ * H z) (hx : x ∈ Ω)
    (ht : Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 o)) :
    H x = deriv H o * G x := by
  have hsec (z : ℂ) : dslope G o z * H z = dslope H o z * G z := by
    have hu := sub_smul_dslope G o z
    have hv := sub_smul_dslope H o z
    rw [smul_eq_mul, g.origin, sub_zero] at hu
    rw [smul_eq_mul, hz, sub_zero] at hv
    rw [← hu, ← hv]
    ring
  have hi (n : ℕ) : dslope G o (F^[n] x) * H x = dslope H o (F^[n] x) * G x := by
    have h' := hsec (F^[n] x)
    rw [coordinate_orbit hm hx he n, coordinate_orbit hm hx g.equation n,
      mul_left_comm, mul_left_comm (dslope H o _)] at h'
    exact mul_left_cancel₀ (pow_ne_zero n hμ) h'
  have hl := (fixed_dslope_tendsto g.analytic g.domain g.center tendsto_const_nhds ht).mul_const
    (H x)
  have hr := (fixed_dslope_tendsto ha g.domain g.center tendsto_const_nhds ht).mul_const
    (G x)
  rw [h₁, one_mul] at hl
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall hi)) hr

end HolomorphicOverlaps
