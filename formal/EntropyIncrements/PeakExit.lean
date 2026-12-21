import EntropyIncrements.StrictContact

/-!
# Exiting a smooth peak

Differentiability of the profile suffices. The proof does not
require a continuous derivative.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

theorem peak_exit {a : ℝ} {f : ℝ → ℝ} (df : Differentiable ℝ f)
    (hp : 0 < f a) (hb : f a < 1) (hm : ∀ t, f t ≤ f a)
    (hr : ∀ t, a < t → f t < f a) :
    ∃ t, a < t ∧ f t ∈ Set.Ioo (0:ℝ) (f a) ∧
      0 < deriv f t + 2*f t*(1-f t) := by
  have hd := (df a).hasDerivAt
  have hl : IsLocalMax f a := Eventually.of_forall hm
  have h₀ := hl.hasDerivAt_eq_zero hd
  rw [h₀] at hd
  let c := f a*(1-f a)
  have hc : 0 < c := mul_pos hp (sub_pos.mpr hb)
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp hd.continuousAt
    (f a/2) (half_pos hp)
  have hsl := hd.tendsto_slope_zero_right.eventually
    (lt_mem_nhds (neg_lt_zero.mpr hc))
  obtain ⟨u,⟨hu,hsmall⟩,hq⟩ :=
    ((eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))).and hsl).exists
  change 0 < u at hu
  change u < ε at hsmall
  have ha : a < a+u := lt_add_of_pos_right _ hu
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) ha
    df.continuous.continuousOn (fun t _ => (df t).hasDerivAt)
  have ht' : f a/2 < f t := by
    have haux : dist t a < ε := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      linarith only [ht.2,hsmall]
    have hh := hclose haux
    rw [Real.dist_eq,abs_lt] at hh
    linarith only [hh.1]
  have hq' : -c < deriv f t := by
    rw [he,add_sub_cancel_left,div_eq_inv_mul]
    exact hq
  have ht₁ := hr t ht.1
  have ht₂ := (half_pos hp).trans ht'
  have hb' : c < 2*f t*(1-f t) := by
    apply lt_trans (b := 2*f t*(1-f a))
    · exact mul_lt_mul_of_pos_right (by linarith only [ht']) (sub_pos.mpr hb)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left ht₁ 1) (by positivity)
  exact ⟨t,ht.1,⟨ht₂,ht₁⟩,by linarith only [hb',hq']⟩

end IntervalCost
end EntropyIncrements
