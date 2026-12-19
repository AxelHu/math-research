import ConditionalPowers.OriginalGraphRelabel
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Function Set
namespace ConditionalPowers.OriginalMixedUnsquare
open FibreMeasure
def sq (x:ℝ):ℝ:=if 0≤x then x^2 else -x^2
def rt (x:ℝ):ℝ:=if 0≤x then Real.sqrt x else -(Real.sqrt (-x))
def line:ℝ≃ᵐℝ where
  toFun:=sq
  invFun:=rt
  left_inv:=by
    intro x;by_cases hx:0≤x
    · simp [rt,sq,hx,Real.sqrt_sq hx]
    · have q:¬0≤-(x^2):=not_le.mpr (neg_lt_zero.mpr (sq_pos_of_ne_zero (lt_of_not_ge hx).ne))
      simp [rt,sq,hx,q,Real.sqrt_sq_eq_abs,abs_of_neg (lt_of_not_ge hx)]
  right_inv:=by
    intro x;by_cases hx:0≤x
    · simp [rt,sq,hx,Real.sqrt_nonneg,Real.sq_sqrt hx]
    · have h:0 < -x:=neg_pos.mpr (lt_of_not_ge hx)
      have q:¬0≤-(Real.sqrt (-x)):=not_le.mpr (neg_lt_zero.mpr (Real.sqrt_pos.mpr h))
      simp [rt,sq,hx,q,Real.sq_sqrt h.le]
  measurable_toFun:=by change Measurable sq;unfold sq;exact Measurable.ite (measurableSet_le measurable_const measurable_id) (measurable_id.pow_const 2) (measurable_id.pow_const 2).neg
  measurable_invFun:=by change Measurable rt;unfold rt;exact Measurable.ite (measurableSet_le measurable_const measurable_id) Real.continuous_sqrt.measurable (Real.continuous_sqrt.measurable.comp measurable_neg).neg
def chart {s:ℕ} (normEdge:Fin s→Bool):(Fin s→ℝ)≃ᵐ(Fin s→ℝ):=MeasurableEquiv.piCongrRight (fun i=>if normEdge i then line else MeasurableEquiv.refl ℝ)
def polynomial {s:ℕ} (normEdge:Fin s→Bool) (v:Fin s→ℝ) (i:Fin s):ℝ:=if normEdge i then (v i)^2 else v i
theorem on_cone {s:ℕ} (normEdge:Fin s→Bool) (y:Fin s→ℝ) (pos:∀ i,normEdge i=true → 0≤y i):chart normEdge y=polynomial normEdge y:=by
  funext i;change (if normEdge i then line else MeasurableEquiv.refl ℝ) (y i)=_
  by_cases h:normEdge i=true
  · simp [h,line,sq,polynomial,pos i h]
  · simp [h,polynomial]
/-- No regularity is assumed of the inverse at a zero length. Absolute continuity passes to true lengths because the FORWARD squaring map on the positive cone is a polynomial and maps null sets to null sets. The signed extension is a measurable bijection, so the ACTUAL conditional probabilities are unchanged up to relabeling. -/
theorem law {s:ℕ} {X:Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ:Measure X) [IsFiniteMeasure μ] (mask:Fin s→Bool) (f:X→Fin s→ℝ) (mf:Measurable f)
    (positive:∀ x i,mask i=true → 0≤f x i) {d:ℝ}
    (ac:μ.map (polynomial mask ∘ f)≪volume) (ed:∀ᵐ v ∂μ.map (polynomial mask ∘ f),exactLocal (condDistrib id (polynomial mask ∘ f) μ v) d):
    μ.map f≪volume ∧ ∀ᵐ u ∂μ.map f,exactLocal (condDistrib id f μ u) d:=by
  let e:=chart mask
  have eq:e ∘ f=polynomial mask ∘ f:=funext fun x=>on_cone _ _ (positive x)
  have diff:Differentiable ℝ (polynomial mask):=by
    intro x;apply differentiableAt_pi.mpr;intro i
    by_cases h:mask i=true
    · simpa [polynomial,h] using (differentiableAt_apply (𝕜:=ℝ) i x).pow 2
    · simpa [polynomial,h] using (differentiableAt_apply (𝕜:=ℝ) i x)
  refine ⟨?_,?_⟩
  · apply Measure.AbsolutelyContinuous.mk;intro B mB zero
    have null:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume diff.differentiableOn zero
    have h:=ac null
    have mm:(μ.map f).map (polynomial mask)=μ.map (polynomial mask ∘ f):=Measure.map_map diff.continuous.measurable mf
    rw [←mm] at h
    exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply_image (μ:=μ.map f) diff.continuous.measurable.aemeasurable B).trans_eq h)
  · rw [←eq] at ed
    have h:∀ᵐ v ∂μ.map (e ∘ f),exactLocal (condDistrib id f μ (e.symm v)) d:=by
      filter_upwards [OriginalGraphRelabel.output μ f mf e,ed] with v eq hv
      rwa [←eq]
    rw [←Measure.map_map e.measurable mf,e.measurableEmbedding.ae_map_iff] at h
    simpa using h
#print axioms on_cone
#print axioms law
end ConditionalPowers.OriginalMixedUnsquare
