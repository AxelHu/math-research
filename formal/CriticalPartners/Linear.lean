import CriticalPartners.Germ

/-! Turning the entropy bounds into an unconditional choice of the sign
for the linear family, including both threshold endpoints. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

theorem germ_of_strict_sign {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (τ : ℝ)
    {s : ℝ} (hs : s ≠ 0) (hpos : ∀ᶠ x in 𝓝[>] 0, 0 < s * f x) : GermSide f τ s := by
  have hne : ¬∀ᶠ x in 𝓝 0, f x = 0 := by
    intro he
    obtain ⟨x, hx, hx'⟩ := (hpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
    simp [hx'] at hx
  obtain ⟨m, g, hg, hg₀, he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  simp only [sub_zero, smul_eq_mul] at he
  refine .inr ⟨m, g, hg, ?_, he⟩
  by_contra! hn
  have hneg := lt_of_le_of_ne hn (mul_ne_zero hs hg₀)
  have h := (hg.continuousAt.tendsto.const_mul s).eventually_lt_const hneg
  obtain ⟨x, hx, hx', hxg, heq⟩ := (hpos.and (eventually_mem_nhdsWithin.and
    ((h.and he).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < x at hx'
  change s * g x < 0 at hxg
  rw [heq] at hx
  have hbad := mul_neg_of_pos_of_neg (pow_pos hx' m) hxg
  linarith

def linear (t c u : ℝ) : ℝ := 2⁻¹ + c * u / √t

def biasSign (c : ℝ) : ℝ := if 2 * c ^ 2 < log 2 then 1 else -1

theorem biasSign_abs (c : ℝ) : |biasSign c| = 1 := by
  unfold biasSign
  split <;> norm_num

theorem linear_analytic (t c : ℝ) : AnalyticAt ℝ (linear t c) 0 := by
  unfold linear
  simp only [div_eq_mul_inv]
  exact analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)

theorem linear_origin (t c : ℝ) : linear t c 0 = 2⁻¹ := by simp [linear]

theorem linear_sign {t : ℝ} (ht : 0 < t) (τ c : ℝ) :
    GermSide (fun u => excess t u (linear t c u)) τ (biasSign c) := by
  apply germ_of_strict_sign (analytic_excess _ (linear_analytic _ _) (linear_origin _ _))
  · exact abs_pos.mp (by rw [biasSign_abs]; norm_num)
  have hid : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hdom : Tendsto (fun u : ℝ => |c * u / √t|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.const_mul c).div_const (√t)).abs
  have hsmall := hdom.eventually_lt_const (by norm_num : (0 : ℝ) < 2⁻¹)
  unfold biasSign linear
  split
  · rename_i hc
    have hlim : Tendsto (fun u : ℝ => 2 * c ^ 2 * u ^ 2 * (4 * log 2 + 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hid.pow 2).const_mul (2 * c ^ 2)).mul_const (4 * log 2 + 2))
    have hpos : 0 < t * (log 2 - 2 * c ^ 2) := mul_pos ht (sub_pos.mpr hc)
    filter_upwards [hsmall, hlim.eventually_lt_const hpos, eventually_mem_nhdsWithin]
      with u hu hbound hpos'
    change 0 < u at hpos'
    rw [one_mul]
    have hl : 0 < log 2 := log_pos (by norm_num)
    have hd : 0 < log 2 - 2 * c ^ 2 := sub_pos.mpr hc
    exact lt_of_lt_of_le (by positivity) (subcritical_gain ht hc hu hbound.le)
  · rename_i hc
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with u hu hpos
    change 0 < u at hpos
    rw [neg_one_mul, neg_pos]
    exact lt_of_le_of_lt (endpoint_loss ht (le_of_not_gt hc) hu)
      (div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hpos 4)) ht)

end CriticalPartners
