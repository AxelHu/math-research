import EntropySubgroups.Window.Envelope

/-!
# Compactly supported subprofiles

We apply the interval estimate for finite real-line profiles only to
a compactly supported curve lying strictly below one. Neither of these
restrictions will be imposed on the original observation.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

variable {a b h : ℝ} {f g : Curve}

theorem area_nested (hf : ∀ t, 0 ≤ f t) {c d : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) : area c d f ≤ area a b f := by
  linarith only [area_nonneg hac hf, area_nonneg hdb hf,
    area_split f a c d, area_split f a d b]

theorem area_cap (hf : ∀ t, f t ≤ 1) (hab : a ≤ b) : area a b f ≤ b - a := by
  rw [← area_one]
  exact area_mono hab (fun t _ => hf t)

private theorem area_zero (hab : a ≤ b) (hz : ∀ t ∈ Set.Icc a b, f t = 0) :
    area a b f = 0 := by
  rw [← (area a b).map_zero]
  exact le_antisymm (area_mono hab (fun t ht => (hz t ht).le))
    (area_mono hab (fun t ht => (hz t ht).ge))

private def compactPrimitive
    (hl : ∀ t ≤ a, f t = 0) (hr : ∀ t ≥ b, f t = 0) :
    Primitive f (area a b f) where
  F := fun x => area a x f
  derivative := area_deriv f a
  start := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_le_atBot a] with t ht
    have he := area_zero ht (f := f) (fun x hx => hl x hx.2)
    linarith only [area_sub f a t a, he, area_zero le_rfl (f := f)
      (a := a) (fun x hx => hl x hx.2)]
  finish := by
    refine (tendsto_const_nhds (x := area a b f)).congr' ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    have he := area_zero ht (f := f) (fun x hx => hr x hx.1)
    linarith only [area_split f a b t, he]

private def compactProfile (hf : ∀ t, f t ∈ Set.Ico (0:ℝ) 1)
    (hl : ∀ t ≤ a, f t = 0) (hr : ∀ t ≥ b, f t = 0) :
    Profile (area a b f) where
  F := fun x => area a x f
  M := fun x => 1 - f x
  derivative := fun t => by simpa using area_deriv f a t
  continuous := continuous_const.sub f.continuous
  start := (compactPrimitive hl hr).start
  finish := (compactPrimitive hl hr).finish
  left := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_le_atBot a] with t ht
    simp [hl t ht]
  right := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    simp [hr t ht]
  unit := fun t => ⟨sub_pos.mpr (hf t).2, sub_le_self _ (hf t).1⟩

private theorem lift_of_odds {r x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1)
    (hy : y < 1) (he : odds y = exp r * odds x) : y = lift r x := by
  rw [odds, odds, ← mul_div_assoc,
    div_eq_div_iff (sub_pos.mpr hy).ne' (sub_pos.mpr hx.2).ne'] at he
  apply (eq_div_iff (denom_pos r ⟨hx.1, hx.2.le⟩).ne').mpr
  linarith only [he]

private theorem tangent_bound {m : ℝ} (hm : 0 ≤ m) (h : ℝ) :
    m + h * (1 - exp (-m)) ≤ log (1 + exp h * (exp m - 1)) := by
  have hp := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hm)
  have hq := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm))
  have hj := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ h)
    (exp_pos (-m)).le hq (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hj
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  rw [Real.exp_add, mul_comm h]
  have hid : exp m * exp (-m) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith only [mul_le_mul_of_nonneg_left hj (exp_pos m).le, hid,
    congrArg (fun t : ℝ => exp h * t) hid]

/-- The compact comparison pays for a full left margin of width `h`.
The upper curve need not be an exact envelope or be strictly below one. -/
theorem compact_bound (hh : 0 ≤ h) (hab : a ≤ b)
    (hf : ∀ t, f t ∈ Set.Ico (0:ℝ) 1)
    (hl : ∀ t ≤ a, f t = 0) (hr : ∀ t ≥ b, f t = 0) (hc : Covers h f g) :
    area a b f + h * (1 - exp (-area a b f)) ≤ area (a - h) b g := by
  let P := compactProfile hf hl hr
  let E := P.envelope hh
  have he (t : ℝ) : ∃ u ∈ Set.Icc 0 h,
      E.g t = lift (2 * min u (h - u)) (f (t + u)) := by
    obtain ⟨u, hu, hu'⟩ := E.attain t
    refine ⟨u, hu, lift_of_odds (hf _) (E.unit t).2 ?_⟩
    simpa only [tent, P, compactProfile, Profile.f, sub_sub_cancel] using hu'
  have heL (t : ℝ) (ht : t ≤ a - h) : E.g t = 0 := by
    obtain ⟨u, hu, hu'⟩ := he t
    rw [hu', hl (t + u) (by linarith only [ht, hu.2]), lift_zero_right]
  have heR (t : ℝ) (ht : b ≤ t) : E.g t = 0 := by
    obtain ⟨u, hu, hu'⟩ := he t
    rw [hu', hr (t + u) (by linarith only [ht, hu.1]), lift_zero_right]
  have hm := area_nonneg hab (u := f) (fun t => (hf t).1)
  apply (tangent_bound hm h).trans
  apply (P.interval E (compactPrimitive heL heR) hh).1.trans
  apply area_mono (by linarith only [hh, hab])
  intro t _
  obtain ⟨u, hu, hu'⟩ := he t
  exact hu'.trans_le (hc t u hu)

end EntropySubgroups.Window
