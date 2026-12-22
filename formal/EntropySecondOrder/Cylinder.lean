import EntropySecondOrder.Frame
import EntropyIncrements.SlidingMinimum

/-!
# A directional derivative argument for bounded time intervals

A quadratic penalty keeps the minimum in a fixed ball. At each point
we need only one differentiable path from earlier times.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric EntropyIncrements

private theorem cylinder_large {k r s : ℝ} (hk : 0 < k) (hr : 1 + k⁻¹ ≤ r)
    (hs : k * r ^ 2 ≤ s) : 1 ≤ s := by
  have h₁ : 1 ≤ r := le_trans (le_add_of_nonneg_right (inv_nonneg.mpr hk.le)) hr
  have h₂ : k⁻¹ ≤ r := le_trans (le_add_of_nonneg_left zero_le_one) hr
  calc
    1 = k * k⁻¹ := (mul_inv_cancel₀ hk.ne').symm
    _ ≤ k * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [h₁,h₂]) hk.le
    _ ≤ s := hs

variable [FiniteDimensional ℝ E]

/-- Monotonicity of the infimum of a coercive family from a one-sided
derivative bound. No global trajectory is postulated. -/
theorem cylinder {a b c k : ℝ} (hab : a ≤ b) (hc : c ≤ 1) (hk : 0 < k)
    {F : ℝ → E → ℝ} (cont : Continuous (fun x : ℝ × E => F x.1 x.2))
    (bound : ∀ t ∈ Icc a b, ∀ z, k * ‖z‖^2 ≤ F t z)
    (start : ∀ z, c ≤ F a z)
    (path : ∀ t ∈ Icc a b, ∀ z, ∃ g : ℝ → E, ∃ d : ℝ, g t = z ∧
      0 ≤ d ∧ HasDerivAt (fun u => F u (g u)) d t)
    (v : E) : c ≤ F b v := by
  by_contra! hlo
  have hlt : a < b := lt_of_le_of_ne hab (by
    intro e
    subst b
    exact hlo.not_ge (start v))
  obtain ⟨ε,hε,hsmall⟩ := exists_between (div_pos (sub_pos.mpr hlo) (sub_pos.mpr hlt))
  let Y (x : ℝ × E) := F x.1 x.2 + ε * (x.1-a)
  have hy : Continuous Y :=
    cont.add (continuous_const.mul (continuous_fst.sub continuous_const))
  have hlow : Y (b,v) < c := by
    change F b v + ε * (b-a) < c
    linarith only [(lt_div_iff₀ (sub_pos.mpr hlt)).mp hsmall]
  let S := closedBall (0 : E) (1 + k⁻¹)
  have out : ∀ u ∈ Icc a b, ∀ z ∉ S, c ≤ Y (u,z) := by
    intro u hu z hz
    have hr : 1 + k⁻¹ ≤ ‖z‖ := by
      simpa only [S, mem_closedBall, dist_zero_right, not_le] using (not_le.mp
        (show ¬dist z 0 ≤ 1 + k⁻¹ from hz)).le
    exact hc.trans ((cylinder_large hk hr (bound u hu z)).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.mpr hu.1))))
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hv : v ∈ S := by_contra (fun h => hlow.not_ge (out b hb v h))
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨⟨t,z⟩,htz,hm⟩ := (isCompact_Icc.prod hS).exists_isMinOn
    (f := Y) ⟨(b,v),mk_mem_prod hb hv⟩ hy.continuousOn
  have ht : t ∈ Icc a b := htz.1
  have hmin : Y (t,z) < c := (hm (mk_mem_prod hb hv)).trans_lt hlow
  have ha : a < t := by
    apply lt_of_le_of_ne ht.1
    intro e
    subst t
    exact hmin.not_ge (by simpa [Y] using start z)
  obtain ⟨g,d,hg,hd,hder⟩ := path t ht z
  have dy : HasDerivAt (fun u => Y (u,g u)) (d + ε) t := by
    simpa only [mul_one] using hder.fun_add (((hasDerivAt_id' t).sub_const a).const_mul ε)
  have hneg := IntervalCost.left_minimum ha dy (by
    intro u hu
    have hu' : u ∈ Icc a b := ⟨hu.1,hu.2.trans ht.2⟩
    rw [hg]
    by_cases hh : g u ∈ S
    · exact hm (mk_mem_prod hu' hh)
    · exact hmin.le.trans (out u hu' _ hh))
  exact (add_pos_of_nonneg_of_pos hd hε).not_ge hneg

end EntropySecondOrder
