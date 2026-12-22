import EntropySecondOrder.Weight

/-!
# The reciprocal and tent tests on a trajectory
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open MeasureTheory
open scoped Topology

namespace Flow

variable {P : Frame E} (U : Flow P)

theorem min_cost (h : U.Ends) {r : ℝ} (hr : ∀ s, U.x r ≤ U.x s) :
    U.mass ≤ -log (U.x r) + 1 - U.delta / U.x r := by
  let g : ℝ → ℝ := fun t => t⁻¹
  have hpos := h.pos r
  have hc : Continuous (g ∘ U.x) := U.contX.inv₀ (fun t => (h.pos t).ne')
  have hd (t : ℝ) : HasDerivAt log (g (U.x t)) (U.x t) :=
    Real.hasDerivAt_log (h.pos t).ne'
  have hb (t : ℝ) : 0 ≤ g (U.x t) ∧ g (U.x t) ≤ (U.x r)⁻¹ :=
    ⟨inv_nonneg.mpr (h.pos t).le, by simpa [g] using one_div_le_one_div_of_le hpos (hr t)⟩
  have he (t : ℝ) : U.f t ≤ g (U.x t) * (U.x t * U.f t) := by
    unfold g
    rw [← mul_assoc,inv_mul_cancel₀ (h.pos t).ne',one_mul]
  have hh := U.occupation h r g log (U.x r)⁻¹ hc hd
    (Real.continuousAt_log one_ne_zero) hb h.integrable he
  rw [log_one,sub_mul,mul_inv_cancel₀ hpos.ne'] at hh
  unfold mass
  rw [div_eq_mul_inv]
  linarith only [hh]

theorem min_exp (h : U.Ends) {r : ℝ} (hr : ∀ t, U.x r ≤ U.x t)
    (hd : 0 ≤ U.delta) : U.x r ≤ exp (1-U.mass) := by
  have hpos := h.pos r
  rw [← Real.log_le_iff_le_exp hpos]
  linarith only [U.min_cost h hr, div_nonneg hd hpos.le]

theorem tent_integrable (h : U.Ends) : Integrable (tent ∘ U.x) := by
  apply h.integrable.mono' (tent_cont.comp U.contX).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖tent (U.x t)‖ ≤ 1 - U.x t
  rw [Real.norm_of_nonneg (tent_nonneg (U.x_bounds t))]
  linarith only [tent_upper (U.x t),(U.x_bounds t).2]

theorem tent_cost (h : U.Ends) {r : ℝ} (hu : U.x r ≤ 2/3) :
    ∫ t, tent (U.x t) ≤ fixedCost + 2/3 * U.x r - 5/3 * U.delta := by
  have hh := U.occupation h r weight G (5/3) (weight_cont.comp U.contX)
    (fun t => G_deriv (U.x t)) (G_deriv 1).continuousAt
    (fun t => weight_bounds _) (U.tent_integrable h) (fun t => (tent_eq (U.x t)).le)
  rw [G_one] at hh
  change ∫ t, (tent ∘ U.x) t ≤ _
  linarith only [hh, G_lower (U.x_bounds r).1 hu]

end Flow

end EntropySecondOrder
