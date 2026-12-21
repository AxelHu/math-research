import EntropyIncrements.Contact

/-!
# A minimum on a rectangle

Moving the output endpoint also earns an integral of rescaled levels.
The comparison in time propagates any lower bound on the initial
vertical edge to every point of the rectangle.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

/-- At a left-sided minimum the derivative is nonpositive. -/
theorem left_minimum {a t r : ℝ} {F : ℝ → ℝ} (hat : a < t)
    (hd : HasDerivAt F r t) (hm : ∀ u ∈ Set.Icc a t, F t ≤ F u) : r ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (sub_neg.mpr hat))] with u hu hlo
  change u < 0 at hu
  change a-t < u at hlo
  rw [smul_eq_mul]
  apply mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le)
  exact sub_nonneg.mpr (hm (t+u) (by constructor <;> linarith only [hu,hlo]))

/-- Lower bound for a derivative in time, checked only where
a shift has not decreased the objective. -/
theorem propagate {a z D : ℝ}
    {F T : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun v : ℝ × ℝ => F v.1 v.2) (Set.univ ×ˢ Set.Icc 0 D))
    (dt : ∀ t d, d ∈ Set.Icc 0 D → HasDerivAt (fun s => F s d) (T t d) t)
    (check : ∀ t, a < t → ∀ d ∈ Set.Icc 0 D,
      (∀ v ∈ Set.Icc 0 d, F t d ≤ F t v) → 0 ≤ T t d)
    (start : ∀ d ∈ Set.Icc 0 D, z ≤ F a d)
    {b r : ℝ} (hab : a ≤ b) (hr : r ∈ Set.Icc 0 D) : z ≤ F b r := by
  by_contra! hlo
  have hlt : a < b := lt_of_le_of_ne hab (fun e => hlo.not_ge (e ▸ start r hr))
  obtain ⟨ε,hε,hsmall⟩ := exists_between
    (div_pos (sub_pos.mpr hlo) (sub_pos.mpr hlt))
  let Y (v : ℝ × ℝ) := F v.1 v.2 + ε*(v.1-a)
  have hc' : ContinuousOn Y (Set.Icc a b ×ˢ Set.Icc 0 D) := by
    exact (hc.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).add
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hlow : Y (b,r) < z := by
    change F b r + ε*(b-a) < z
    linarith only [(lt_div_iff₀ (sub_pos.mpr hlt)).mp hsmall]
  have mem : (b,r) ∈ Set.Icc a b ×ˢ Set.Icc 0 D :=
    Set.mk_mem_prod ⟨hab,le_rfl⟩ hr
  obtain ⟨⟨t,d⟩,⟨ht,hu⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_,mem⟩ hc'
  change t ∈ Set.Icc a b at ht
  change d ∈ Set.Icc 0 D at hu
  have ha : a < t := by
    apply lt_of_le_of_ne ht.1
    intro e
    subst t
    have he : Y (a,d) < z := (hm mem).trans_lt hlow
    simpa [Y] using (he.not_ge (by simpa [Y] using start d hu))
  have hs : 0 ≤ T t d := by
    apply check t ha d hu
    intro v hv
    have hv' : v ∈ Set.Icc 0 D := ⟨hv.1,hv.2.trans hu.2⟩
    exact le_of_add_le_add_right (hm (Set.mk_mem_prod ht hv'))
  have de : HasDerivAt (fun s => Y (s,d)) (T t d + ε) t := by
    simpa only [mul_one] using (dt t d hu).fun_add
      (((hasDerivAt_id' t).sub_const a).const_mul ε)
  have hneg := left_minimum ha de (fun s hs' => hm (Set.mk_mem_prod
    (show s ∈ Set.Icc a b from ⟨hs'.1,hs'.2.trans ht.2⟩) hu))
  exact (add_pos_of_nonneg_of_pos hs hε).not_ge hneg

end IntervalCost
end EntropyIncrements
