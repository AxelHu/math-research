import EntropySecondOrder.Variation

/-!
# Occupation of levels by the first entry

The image of 2 Q dt dominates Lebesgue measure above the minimum.
We use its action on scalar primitives to avoid an auxiliary measure.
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

theorem minimum (h : U.Ends) : ∃ t, ∀ s, U.x t ≤ U.x s := by
  by_cases H : ∀ t, U.x t = 1
  · exact ⟨0,fun s => (H 0).trans_le (H s).ge⟩
  push Not at H
  obtain ⟨t,ht⟩ := H
  have lt := lt_of_le_of_ne (U.x_bounds t).2 ht
  obtain ⟨a,ha⟩ := eventually_atBot.mp (h.start.eventually_const_lt lt)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h.finish.eventually_const_lt lt)
  have hat : a < t := lt_of_not_ge fun h => (ha t h).false
  have htb : t < b := lt_of_not_ge fun h => (hb t h).false
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMinOn (f := U.x)
    ⟨t,show t ∈ Icc a b from ⟨hat.le,htb.le⟩⟩ U.contX.continuousOn
  refine ⟨r,fun s => ?_⟩
  have hrt := hr (show t ∈ Icc a b from ⟨hat.le,htb.le⟩)
  rcases le_total s a with hs|hs
  · exact hrt.trans (ha s hs).le
  rcases le_total b s with ht'|ht'
  · exact hrt.trans (hb s ht').le
  exact hr (show s ∈ Icc a b from ⟨hs,ht'⟩)

/-- An antiderivative is only required at points in the range of x,
which allows the reciprocal weight without a singular endpoint. -/
theorem occupation (h : U.Ends) (r : ℝ) (g G : ℝ → ℝ) (C : ℝ)
    (hg : Continuous (g ∘ U.x)) (dG : ∀ t, HasDerivAt G (g (U.x t)) (U.x t))
    (hc : ContinuousAt G 1) (hb : ∀ t, 0 ≤ g (U.x t) ∧ g (U.x t) ≤ C)
    {fee : ℝ → ℝ} (hi : Integrable fee)
    (he : ∀ t, fee t ≤ g (U.x t) * (U.x t * U.f t)) :
    ∫ t, fee t ≤ G 1 - G (U.x r) + (U.x r - U.delta) * C := by
  let v := g ∘ U.x
  have hv : ∀ᵐ t ∂volume, ‖v t‖ ≤ C := Eventually.of_forall fun t => by
    change ‖g (U.x t)‖ ≤ C
    rw [Real.norm_of_nonneg (hb t).1]
    exact (hb t).2
  have iv : Integrable (fun t => v t * U.dx t) :=
    (U.intDX h).bdd_mul hg.aestronglyMeasurable hv
  have iq : Integrable (fun t => v t * U.Q t) :=
    (U.intQ h).bdd_mul hg.aestronglyMeasurable hv
  have d (t : ℝ) : HasDerivAt (G ∘ U.x) (v t * U.dx t) t := (dG t).comp t (U.dx_eq t)
  have hx := integral_of_hasDerivAt_of_tendsto d iv
    (hc.tendsto.comp h.start) (hc.tendsto.comp h.finish)
  have h₁ : ∫ t, fee t ≤ 2 * ∫ t, v t * U.Q t := by
    have hle : ∫ t, fee t ≤ ∫ t, 2 * (v t * U.Q t) + (1/2 : ℝ) * (v t * U.dx t) := by
      apply integral_mono hi ((iq.const_mul 2).add (iv.const_mul (1/2)))
      intro t
      change fee t ≤ 2 * (v t * U.Q t) + (1/2 : ℝ) * (v t * U.dx t)
      apply (he t).trans
      dsimp only [v,Function.comp_apply]
      linarith only [mul_le_mul_of_nonneg_left (U.dx_lower t) (hb t).1]
    rw [integral_add (iq.const_mul 2) (iv.const_mul (1/2)),
        integral_const_mul,integral_const_mul,hx,sub_self,mul_zero,add_zero] at hle
    exact hle
  let u := fun t => v t * U.dx t - C * U.dx t
  let w := fun t => (2*C) * U.Q t - 2 * (v t * U.Q t)
  have iu : Integrable u := iv.sub ((U.intDX h).const_mul C)
  have iw : Integrable w := ((U.intQ h).const_mul (2*C)).sub (iq.const_mul 2)
  have hw (t : ℝ) : 0 ≤ w t := by
    dsimp only [w,v,Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_right (hb t).2 (U.q_bounds t).1]
  have h₂ : ∫ t in Iic r, u t ≤ ∫ t, w t := by
    apply le_trans _ (setIntegral_le_integral (s := Iic r) iw (Eventually.of_forall hw))
    apply setIntegral_mono_on iu.integrableOn iw.integrableOn measurableSet_Iic
    intro t _
    dsimp only [u,w,v,Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left (U.dx_neg t) (sub_nonneg.mpr (hb t).2)]
  have d' (t : ℝ) : HasDerivAt (fun t => G (U.x t) - C * U.x t) (u t) t :=
    (d t).fun_sub ((U.dx_eq t).const_mul C)
  have H := integral_Iic_of_hasDerivAt_of_tendsto' (a := r) (fun t _ => d' t)
    iu.integrableOn ((hc.tendsto.comp h.start).sub (h.start.const_mul C))
  rw [H] at h₂
  unfold w at h₂
  rw [integral_sub ((U.intQ h).const_mul (2*C)) (iq.const_mul 2),
    integral_const_mul, integral_const_mul] at h₂
  unfold delta B
  linarith only [h₁,h₂]

end Flow

end EntropySecondOrder
