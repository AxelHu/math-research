import DependentRotations.WeakTranslate
import DependentRotations.WeakRepresentation

/-!
# A single continuous test in one fiber of the regular representation
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {I G K : Type*} [DecidableEq I] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

def onLabel (μ : Measure G) [IsProbabilityMeasure μ] (i : I) :
    C(G,ℝ) →L[ℝ] FiberSpace I μ :=
  (lp.singleContinuousLinearMap ℝ (fun _ : I => Lp ℝ 2 μ) 2 i).comp (intoL2 μ)

theorem onLabel_bound (i : I) (f : C(G,ℝ)) : ‖onLabel μ i f‖ ≤ ‖f‖ := by
  rw [onLabel, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    lp.norm_single (by norm_num : (0:ENNReal) < 2)]
  exact intoL2_bound f

theorem onLabel_self (i : I) (f : C(G,ℝ)) : onLabel μ i f i = intoL2 μ f := by
  rw [onLabel, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    lp.single_apply_self]

theorem onLabel_ne (i j : I) (hj : j ≠ i) (f : C(G,ℝ)) : onLabel μ i f j = 0 := by
  rw [onLabel, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    lp.single_apply_ne _ _ _ hj]

namespace CosetData
variable [Group K] [Group I] [Group G] [ContinuousMul G] [MeasurableMul G]
  [μ.IsMulLeftInvariant] {d : G → G → ℝ} (c : CosetData K I μ d)

theorem right_onLabel (i : I) (f : C(G,ℝ)) (h : G) :
    c.right h (onLabel μ i (centeredTest μ f)) = onLabel μ i (translated μ f h) := by
  apply lp.ext
  funext j
  have hj : c.flow.index (c.incl h) j = j := by
    change j * c.label (c.incl h) = j
    rw [c.kernel, mul_one]
  have hmp := c.flow.mp (c.incl h) j
  change Lp.compMeasurePreserving _ hmp
      (onLabel μ i (centeredTest μ f) (c.flow.index (c.incl h) j)) =
      onLabel μ i (translated μ f h) j
  rw [hj]
  by_cases he : j = i
  · subst j
    rw [onLabel_self, onLabel_self]
    apply Lp.ext
    have hz : ⇑(intoL2 μ (centeredTest μ f)) =ᵐ[μ] ⇑(centeredTest μ f) :=
      ContinuousMap.coeFn_toLp μ _
    refine (Lp.coeFn_compMeasurePreserving _ hmp).trans
      ((hmp.quasiMeasurePreserving.ae_eq hz).trans ?_)
    have heq : (⇑(centeredTest μ f)) ∘ c.flow.fiber (c.incl h) i =
        ⇑(translated μ f h) := by
      funext g
      change centeredTest μ f (c.fiber (c.incl h) i g) = centeredTest μ f (g*h)
      rw [c.fiber_incl]
    rw [heq]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ _).symm
  · rw [onLabel_ne _ _ he, onLabel_ne _ _ he, map_zero]

theorem centered_onLabel {L : ℝ} (hi : ∀ x g h, d (x*g) (x*h) = d g h)
    (i : I) {f : C(G,ℝ)} (hf : ∀ g h, ‖f g - f h‖ ≤ d g h * L) :
    CenteredOrbit μ (orbitAction c.right) d (onLabel μ i (centeredTest μ f)) L := by
  have hF : Integrable (translated μ f) μ := compact_integrable (translated μ f).continuous
  have he : (fun h => orbitAction c.right h (onLabel μ i (centeredTest μ f))) =
      (onLabel μ i) ∘ (translated μ f) := funext (c.right_onLabel i f)
  constructor
  · rw [he]
    exact (onLabel μ i).integrable_comp hF
  · rw [he]
    exact ((onLabel μ i).integral_comp_comm hF).trans
      (by rw [translated_zero, map_zero])
  · intro g h
    change ‖c.right g _ - c.right h _‖ ≤ _
    rw [c.right_onLabel, c.right_onLabel, ← map_sub]
    exact (onLabel_bound _ _).trans (translated_bound hi hf g h)

end CosetData
end DependentRotations.Mixing
