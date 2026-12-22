import EntropySecondOrder.Estimate

/-!
# Costs under a changing integrable majorant

We know the total integral of the majorant by the channel endpoints.
Clipping both the cost and its complement at their limiting values
avoids a single dominating function for the sequence of truncations.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

private theorem clipped_lower {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ n, Integrable (f n)) (hg : Integrable g)
    (hp : ∀ n t, 0 ≤ f n t)
    (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (∫ t, g t)) ∧ ∀ n, a n ≤ ∫ t, f n t := by
  have hq (t) := ge_of_tendsto' (ht t) (fun n => hp n t)
  refine ⟨fun n => ∫ t, min (f n t) (g t), ?_,
    fun n => integral_mono ((hi n).inf hg) (hi n) inf_le_left⟩
  apply tendsto_integral_of_dominated_convergence g
    (fun n => ((hi n).inf hg).aestronglyMeasurable) hg
  · intro n
    refine Eventually.of_forall fun t => ?_
    change ‖min (f n t) (g t)‖ ≤ g t
    rw [Real.norm_of_nonneg (le_min (hp n t) (hq t))]
    exact min_le_right _ _
  · refine Eventually.of_forall fun t => ?_
    simpa only [min_self] using (ht t).min
      (tendsto_const_nhds (x := g t) (f := (atTop : Filter ℕ)))

theorem between_integrals {u v : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hu : ∀ n, Integrable (u n)) (hv : ∀ n, Integrable (v n))
    (hb : Integrable b) (hp : ∀ n t, 0 ≤ u n t ∧ u n t ≤ v n t)
    (ht : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 (a t)))
    (hk : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (b t)))
    (hm : Tendsto (fun n => ∫ t, v n t) atTop (𝓝 (∫ t, b t))) :
    Integrable a ∧ Tendsto (fun n => ∫ t, u n t) atTop (𝓝 (∫ t, a t)) := by
  have ha : Integrable a := by
    have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hu n).aestronglyMeasurable) (Eventually.of_forall ht)
    refine hb.mono' hmeas (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (ge_of_tendsto' (ht t) (fun n => (hp n t).1))]
    exact le_of_tendsto_of_tendsto' (ht t) (hk t) (fun n => (hp n t).2)
  obtain ⟨p,hp₁,hp₂⟩ := clipped_lower hu ha (fun n t => (hp n t).1) ht
  obtain ⟨q,hq₁,hq₂⟩ := clipped_lower (fun n => (hv n).sub (hu n)) (hb.sub ha)
    (fun n t => sub_nonneg.mpr (hp n t).2) (fun t => (hk t).sub (ht t))
  have ht' := hm.sub hq₁
  simp only [Pi.sub_apply, integral_sub hb ha, sub_sub_cancel] at ht'
  refine ⟨ha, tendsto_of_tendsto_of_tendsto_of_le_of_le hp₁ ht' hp₂ (fun n => ?_)⟩
  have hd := hq₂ n
  simp only [Pi.sub_apply, integral_sub (hv n) (hu n)] at hd
  exact le_sub_comm.mp hd

end EntropySecondOrder
