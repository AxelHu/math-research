import HolomorphicOverlaps.PlaneKoenigs

/-!
# Strict contraction at a fixed point of a relatively compact map

A small dilation about the fixed point is still a self-map. Its positive
iterates are uniformly bounded, so Schwarz applied on one source disk
forces the dilated derivative to have modulus at most one.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {Ω K : Set ℂ} {o : ℂ} {F : ℂ → ℂ}

lemma fixed_deriv_le_one (hd : IsOpen Ω) (ha : AnalyticOnNhd ℂ F Ω)
    (hm : MapsTo F Ω Ω) (hb : Bornology.IsBounded (F '' Ω)) (ho : o ∈ Ω)
    (hf : F o = o) : ‖deriv F o‖ ≤ 1 := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds ho)
  obtain ⟨M, _, hM⟩ := hb.subset_closedBall_lt 0 o
  have hbound (n : ℕ) : ‖deriv F o‖ ^ (n + 1) ≤ M / r := by
    rw [← norm_pow, ← ((ha o ho).differentiableAt.hasDerivAt.iterate o hf (n + 1)).deriv]
    apply Complex.norm_deriv_le_div_of_mapsTo_ball
      ((ha.differentiableOn.iterate hm (n + 1)).mono hs) _ hr
    rw [iterate_fixed hf]
    intro z hz
    rw [iterate_succ_apply']
    exact hM (mem_image_of_mem _ (hm.iterate n (hs hz)))
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / r) h
  exact (not_lt.mpr (hbound n)) (hn.trans_le
    (pow_le_pow_right₀ h.le (Nat.le_succ n)))

theorem fixed_deriv_lt_one (hd : IsOpen Ω) (ha : AnalyticOnNhd ℂ F Ω)
    (hk : IsCompact K) (hs : K ⊆ Ω) (hm : MapsTo F Ω K) (ho : o ∈ Ω)
    (hf : F o = o) : ‖deriv F o‖ < 1 := by
  obtain ⟨r, hr, hsub⟩ := hk.exists_cthickening_subset_open hd hs
  obtain ⟨M, hM, hm'⟩ := hk.isBounded.subset_closedBall_lt 0 o
  let t := r / M
  have ht : 0 < t := div_pos hr hM
  let a := ((1 + t : ℝ) : ℂ)
  let G := fun z => o + a * (F z - o)
  have hs' (z : ℂ) (hz : z ∈ Ω) : G z ∈ cthickening r K := by
    have he : G z - F z = (t : ℂ) * (F z - o) := by
      unfold G a
      push_cast
      ring
    apply mem_cthickening_of_dist_le _ _ _ _ (hm hz)
    rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hu := mem_closedBall.mp (hm' (hm hz))
    rw [dist_eq_norm] at hu
    exact (mul_le_mul_of_nonneg_left hu ht.le).trans_eq (div_mul_cancel₀ r hM.ne')
  have hg : AnalyticOnNhd ℂ G Ω :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul (ha.sub analyticOnNhd_const))
  have hi : MapsTo G Ω (cthickening r K) := fun x hx => hs' x hx
  have hh := fixed_deriv_le_one hd hg (hi.mono_right hsub)
    (hk.cthickening.isBounded.subset hi.image_subset) ho (by simp [G, hf])
  have he : deriv G o = a * deriv F o :=
    ((((ha o ho).differentiableAt.hasDerivAt.sub_const o).const_mul a).const_add o).deriv
  rw [he, norm_mul, show ‖a‖ = 1 + t by
    rw [show a = ((1 + t : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]] at hh
  by_contra! h
  exact (not_lt.mpr hh) (lt_of_lt_of_le (by linarith : 1 < 1 + t)
    (le_mul_of_one_le_right (by linarith) h))

end HolomorphicOverlaps
