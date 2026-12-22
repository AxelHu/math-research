import EntropySecondOrder.Backward

/-!
# Integrating the derivative estimate and removing both endpoints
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

def B := ∫ t, U.Q t
def mass := ∫ t, U.f t
def delta := 1 - 2 * U.B

theorem intDX (h : U.Ends) : Integrable U.dx := by
  let p : ℝ → ℝ := fun t => U.dx t + 2 * U.Q t
  have hpos (t : ℝ) : 0 ≤ p t := by
    unfold p
    linarith only [U.dx_neg t]
  have hc : Continuous p := U.contDX.add (continuous_const.mul U.contQ)
  have h₁ := h.start.comp (tendsto_neg_atTop_atBot (G := ℝ))
  have h₂ := h.finish.sub h₁
  have h₃ := intervalIntegral_tendsto_integral (U.intQ h)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have ht := h₂.add (h₃.const_mul 2)
  have hip : Integrable p := by
    apply integrable_of_intervalIntegral_norm_tendsto _
      (fun t : ℝ => hc.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id
    apply ht.congr'
    filter_upwards with t
    simp only [Real.norm_of_nonneg (hpos _),p,Function.comp_apply,id]
    rw [intervalIntegral.integral_add (U.contDX.intervalIntegrable _ _)
      ((show Continuous (fun s => 2 * U.Q s) from continuous_const.mul U.contQ).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := U.x)
        (fun t _ => U.dx_eq t) (U.contDX.intervalIntegrable _ _)]
  apply (hip.sub ((U.intQ h).const_mul 2)).congr
  exact Eventually.of_forall fun t => by simp [p]

theorem tv (h : U.Ends) : ∫ t, |U.dx t| ≤ 4 * U.B := by
  have hh := U.intDX h
  have hz := integral_of_hasDerivAt_of_tendsto U.dx_eq hh h.start h.finish
  have hs := (U.intQ h).const_mul 4
  calc
    _ ≤ ∫ t, U.dx t + 4 * U.Q t := by
      apply integral_mono hh.abs (hh.add hs)
      intro t
      change |U.dx t| ≤ U.dx t + 4 * U.Q t
      exact abs_le.mpr ⟨by linarith only [U.dx_neg t],
        by linarith only [(U.q_bounds t).1]⟩
    _ = _ := by rw [integral_add hh hs, hz, integral_const_mul, sub_self, zero_add]; rfl

variable [FiniteDimensional ℝ E]

theorem backward (h : U.Ends) :
    U.delta ≤ 2 * exp (-2 * U.mass + 2 * ∫ t, U.loss t) := by
  have hx := h.start.comp (tendsto_neg_atTop_atBot (G := ℝ))
  have hr := intervalIntegral_tendsto_integral (U.intRate h)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have hq := intervalIntegral_tendsto_integral (U.intQ h)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have hh := le_of_tendsto_of_tendsto
    (hx.sub ((Real.continuous_exp.continuousAt.tendsto.comp (hr.const_mul (-2))).const_mul 2)) (hq.const_mul 2) (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact U.interval (neg_le_self ht))
  change 1 - 2 * exp (-2 * ∫ t, U.f t - U.loss t) ≤ 2 * U.B at hh
  rw [integral_sub h.integrable (U.intLoss h), mul_sub, neg_mul, neg_mul,
    sub_neg_eq_add] at hh
  unfold delta mass
  rw [neg_mul]
  linarith only [hh]

end Flow

end EntropySecondOrder
