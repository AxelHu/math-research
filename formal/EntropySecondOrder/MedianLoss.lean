import EntropySecondOrder.Smoothing
import EntropySecondOrder.Levels

/-!
# Cost of the averaged first entry

Apply the median estimate to 1-x, an integrable function, and use the
linear term removed from the tent only through a difference of deficits.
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

def Averaged := ∀ t, 1 - U.y t = smooth U.f t

theorem f_small (t : ℝ) : ‖U.f t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (U.f_nonneg _)]
  exact sub_le_self _ (U.x_bounds t).1

theorem y_limit {l : Filter ℝ} [l.IsCountablyGenerated] (ha : U.Averaged)
    (ht : ∀ u, Tendsto (fun t => U.x (t+u)) l (𝓝 1)) :
    Tendsto U.y l (𝓝 1) := by
  have hl : ∀ u, Tendsto (fun t => U.f (t+u)) l (𝓝 0) := by
    intro u
    simpa only [sub_self] using (ht u).const_sub 1
  have h := (smooth_limit U.contF U.f_small hl).const_sub 1
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun t => by rw [← ha t,sub_sub_cancel])

theorem y_bounds (ha : U.Averaged) (t : ℝ) : U.y t ∈ Icc (0:ℝ) 1 := by
  have hy := U.avg t P.e
  rw [P.first,P.dot] at hy
  have h : 0 ≤ smooth U.f t := integral_nonneg
    (fun u => mul_nonneg (kernel_nonneg u) (U.f_nonneg _))
  rw [← ha t] at h
  exact ⟨by linarith only [hy,(U.contra t).nonneg P.e],by linarith only [h]⟩

theorem smooth_tent_int (h : U.Ends) (ha : U.Averaged) :
    Integrable (tent ∘ U.y) := by
  apply (smooth_int h.integrable U.contF).mono' (tent_cont.comp U.contY).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖tent (U.y t)‖ ≤ _
  rw [← ha t, Real.norm_of_nonneg (tent_nonneg (U.y_bounds ha t))]
  linarith only [tent_upper (U.y t),(U.y_bounds ha t).2]

theorem median_loss (h : U.Ends) (ha : U.Averaged) :
    ∫ t, U.loss t ≤ (∫ t, tent (U.x t)) + (5/6)*log 2*(1-U.delta) := by
  have hl := U.y_limit ha (l := atBot)
    (fun u => h.start.comp (show Tendsto (fun t : ℝ => t + u) atBot atBot by
      apply tendsto_atBot.2
      intro r
      filter_upwards [eventually_le_atBot (r-u)] with t h
      linarith only [h]))
  have hr := U.y_limit ha (l := atTop)
    (fun u => h.finish.comp (show Tendsto (fun t : ℝ => t + u) atTop atTop by
      apply tendsto_atTop.2
      intro r
      filter_upwards [eventually_ge_atTop (r-u)] with t h
      linarith only [h]))
  have hi := U.smooth_tent_int h ha
  apply le_trans (U.loss_cost h hi hl hr)
  let f₀ := fun t => U.f (t+mid)
  let x₀ := fun t => tent (U.x (t+mid))
  let m := smooth U.f
  have im : Integrable m := smooth_int h.integrable U.contF
  have if₀ : Integrable f₀ := h.integrable.comp_add_right mid
  have ix₀ : Integrable x₀ := (U.tent_integrable h).comp_add_right mid
  have ie : Integrable (fun t => f₀ t - m t) := if₀.sub im
  have ic : Integrable (fun t => |m t - f₀ t|) := (im.sub if₀).abs
  have hv : ∫ t, |m t - f₀ t| ≤ log 2 * (1-U.delta) := by
    have hdf (t : ℝ) : HasDerivAt U.f (-U.dx t) t := (U.dx_eq t).const_sub 1
    have hh := middle_difference (d := fun t => -U.dx t) hdf
      (U.intDX h).neg U.contDX.neg h.integrable U.f_small
    simp only [abs_neg] at hh
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left (U.tv h) mid_pos.le).trans
    unfold mid delta
    exact le_of_eq (by ring)
  have hsum : (∫ t, tent (U.y t)) ≤
      ∫ t, x₀ t + (1/6)*(f₀ t - m t) + (5/6)*|m t-f₀ t| := by
    apply integral_mono hi ((ix₀.add (ie.const_mul (1/6))).add (ic.const_mul (5/6)))
    intro t
    change tent (U.y t) ≤ tent (U.x (t+mid)) + (1/6) * (1-U.x (t+mid) - smooth U.f t) +
      (5/6)*|smooth U.f t-(1-U.x (t+mid))|
    rw [← ha t,sub_sub_sub_cancel_left,abs_sub_comm,sub_sub_sub_cancel_left]
    linarith only [tent_lip (U.y t) (U.x (t+mid))]
  have hs : ∫ t, f₀ t - m t = 0 := by
    rw [integral_sub if₀ im]
    unfold f₀ m
    rw [integral_add_right_eq_self,smooth_mass h.integrable U.contF,sub_self]
  have hx : ∫ t, x₀ t = ∫ t, tent (U.x t) := integral_add_right_eq_self (tent ∘ U.x) mid
  have ixx : Integrable (fun t => x₀ t + (1/6)*(f₀ t - m t)) := ix₀.add (ie.const_mul (1/6))
  rw [integral_add ixx (ic.const_mul (5/6)),
      integral_add ix₀ (ie.const_mul (1/6)),integral_const_mul,integral_const_mul,hx,hs] at hsum
  linarith only [hsum,hv]

end Flow

end EntropySecondOrder
