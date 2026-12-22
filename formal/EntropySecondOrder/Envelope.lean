import EntropySecondOrder.Weight

/-!
# A corner in the level cost

The two affine pieces have an elementary primitive. Work with the
minimum of two differentiable functions rather than differentiating
at the corner.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace EntropySecondOrder

theorem min_growth {F G p q : ℝ → ℝ}
    (df : ∀ t, HasDerivAt F (p t) t) (dg : ∀ t, HasDerivAt G (q t) t)
    (h₁ : ∀ t, F t ≤ G t → 0 ≤ p t) (h₂ : ∀ t, G t ≤ F t → 0 ≤ q t) :
    Monotone (fun t => min (F t) (G t)) := by
  intro a b hab
  by_contra! hlo
  have hlt := lt_of_le_of_ne hab (by intro e; subst b; exact hlo.false)
  let M := fun t => min (F t) (G t)
  have hf := continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt)
  have hg := continuous_iff_continuousAt.mpr (fun t => (dg t).continuousAt)
  change M b < M a at hlo
  obtain ⟨ε,hε,hs⟩ := exists_between (div_pos (sub_pos.mpr hlo) (sub_pos.mpr hlt))
  let W := fun t => M t + ε * (t-a)
  have hw : Continuous W := (hf.min hg).add (continuous_const.mul
    (continuous_id'.sub continuous_const))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    ⟨b,show b ∈ Icc a b from ⟨hab,le_rfl⟩⟩ hw.continuousOn
  have ha : a < t := lt_of_le_of_ne ht.1 (by
    intro e
    subst t
    have h : W a ≤ W b := hm (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
    unfold W at h
    linarith only [h,(lt_div_iff₀ (sub_pos.mpr hlt)).mp hs])
  have H {V : ℝ → ℝ} {r : ℝ} (hd : HasDerivAt V r t) (hr : 0 ≤ r)
      (he : M t = V t) (hh : ∀ u, M u ≤ V u) : False := by
    have hder := hd.fun_add (((hasDerivAt_id' t).sub_const a).const_mul ε)
    have hx := EntropyIncrements.IntervalCost.left_minimum ha hder (by
      intro u hu
      rw [← he]
      exact (hm (show u ∈ Icc a b from ⟨hu.1,hu.2.trans ht.2⟩)).trans
        (add_le_add_left (hh u) _))
    linarith only [hx,hε,hr]
  rcases le_total (F t) (G t) with h|h
  · exact H (df t) (h₁ t h) (min_eq_left h) (fun _ => min_le_left _ _)
  · exact H (dg t) (h₂ t h) (min_eq_right h) (fun _ => min_le_right _ _)

def cap (y : ℝ) := min (y/2) (y/3+1/15)

theorem cap_cont : Continuous cap :=
  (continuous_id'.div_const _).min ((continuous_id'.div_const _).add continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Flow
variable {P : Frame E} (U : Flow P)

theorem loss_interval {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, U.loss t ≤ (∫ t in a..b, tent (U.y t)) + cap (U.y b) - cap (U.y a) := by
  let F (t : ℝ) := (∫ s in a..t, tent (U.y s)) - ∫ s in a..t, U.loss s
  have dF : ∀ t, HasDerivAt F (tent (U.y t) - U.loss t) t := fun t =>
    (EntropyIncrements.area_deriv ⟨_,tent_cont.comp U.contY⟩ a t).fun_sub
      (EntropyIncrements.area_deriv ⟨_,U.contLoss⟩ a t)
  have hg (t : ℝ) := (dF t).fun_add ((U.dy t).div_const 2)
  have hh (t : ℝ) := (dF t).fun_add (((U.dy t).div_const 3).add_const (1/15))
  have hm := min_growth hg hh (by
    intro t ht
    have H : U.y t ≤ 2*(1-U.y t)/3 := by linarith
    unfold tent loss Frame.loss
    rw [min_eq_left H]
    linarith only [min_le_left (2*U.y t-P.x (U.A t)) (2*P.f (U.A t)/3)]) (by
    intro t ht
    have H : 2*(1-U.y t)/3 ≤ U.y t := by linarith
    unfold tent loss Frame.loss
    rw [min_eq_right H]
    have h := min_le_right (2*U.y t-P.x (U.A t)) (2*P.f (U.A t)/3)
    unfold Frame.f at h ⊢
    linarith only [h]) hab
  have h : F a + cap (U.y a) ≤ F b + cap (U.y b) := by
    unfold cap
    simp only [min_add_add_left] at hm
    exact hm
  have h₀ : F a = 0 := by simp [F]
  rw [h₀] at h
  unfold F at h
  linarith only [h]

theorem loss_cost (h : U.Ends) (hi : Integrable (tent ∘ U.y))
    (hl : Tendsto U.y atBot (𝓝 1)) (hr : Tendsto U.y atTop (𝓝 1)) :
    ∫ t, U.loss t ≤ ∫ t, tent (U.y t) := by
  have hb := tendsto_neg_atTop_atBot (G := ℝ)
  have h₁ := intervalIntegral_tendsto_integral (U.intLoss h) hb tendsto_id
  have h₂ := intervalIntegral_tendsto_integral hi hb tendsto_id
  have H := le_of_tendsto_of_tendsto h₁
    ((h₂.add (cap_cont.continuousAt.tendsto.comp hr)).sub
      (cap_cont.continuousAt.tendsto.comp (hl.comp hb))) (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact U.loss_interval (neg_le_self ht))
  rw [add_sub_cancel_right] at H
  exact H

end Flow

end EntropySecondOrder
