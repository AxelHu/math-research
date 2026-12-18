import MultiplicativeConvolutions.ActualObservationChain

/-! A genuine product split implies the conditional law of any observed
tail after the finite preceding word equals the tail factor. -/
noncomputable section
namespace MultiplicativeConvolutions.IndependentObservationFibers
open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open scoped Classical ENNReal BigOperators

variable {X W Y B : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
  [MeasurableSpace B] [MeasurableSingletonClass W] [MeasurableSingletonClass B]
  [Fintype W] [Fintype B]

omit [Fintype W] in
theorem weight_prefix_eq (Q : Measure X) (w : X→W) (hw : Measurable w) (v : X→Y)
    (hv : Measurable v) (P : Measure W) (R : Measure Y) [IsProbabilityMeasure R]
    (h : Q.map (fun x=>(w x,v x))=P.prod R) (a : W) :
    Q (w ⁻¹' {a})=P {a} := by
  have he : w ⁻¹' {a}=(fun x=>(w x,v x)) ⁻¹' (({a} : Set W)×ˢ (Set.univ : Set Y)) := by
    ext x
    simp
  rw [he,←Measure.map_apply (hw.prodMk hv) ((measurableSet_singleton a).prod MeasurableSet.univ),
    h,Measure.prod_prod,measure_univ,mul_one]

omit [Fintype W] in
theorem fiber_tail_eq (Q : Measure X) (w : X→W) (hw : Measurable w) (v : X→Y)
    (hv : Measurable v) (P : Measure W) [IsFiniteMeasure P] (R : Measure Y) [IsProbabilityMeasure R]
    (h : Q.map (fun x=>(w x,v x))=P.prod R) (a : W) (ha : P {a}≠0) :
    (fiberLaw Q w a).map v=R := by
  ext s hs
  rw [Measure.map_apply hv hs,fiberLaw,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hv hs),weight_prefix_eq Q w hw v hv P R h a]
  have he : v ⁻¹' s ∩ w ⁻¹' {a}=(fun x=>(w x,v x)) ⁻¹' (({a} : Set W)×ˢ s) := by
    ext x
    simp; tauto
  rw [he,←Measure.map_apply (hw.prodMk hv) ((measurableSet_singleton _).prod hs),h,Measure.prod_prod,
    ←mul_assoc,ENNReal.inv_mul_cancel ha (measure_ne_top _ _),one_mul]

omit [Fintype W] in
theorem fiber_obsEntropy_eq (Q : Measure X) (w : X→W) (hw : Measurable w)
    (v : X→Y) (hv : Measurable v)
    (P : Measure W) [IsProbabilityMeasure P] (R : Measure Y) [IsProbabilityMeasure R]
    (h : Q.map (fun x=>(w x,v x))=P.prod R)
    (g : X→B) (G : W→Y→B) (hG : ∀ a,Measurable (G a))
    (hEq : ∀ᵐ x ∂Q,g x=G (w x) (v x)) (a : W) (ha : P {a}≠0) :
    obsEntropy (fiberLaw Q w a) g=obsEntropy R (G a) := by
  unfold obsEntropy
  congr 1
  funext b
  unfold obsWeight
  congr 1
  rw [←fiber_tail_eq Q w hw v hv P R h a ha,Measure.map_apply hv (hG a (measurableSet_singleton b))]
  have hSets : (g ⁻¹' {b} ∩ w ⁻¹' {a} : Set X) =ᵐ[Q]
      (v ⁻¹' (G a ⁻¹' {b}) ∩ w ⁻¹' {a} : Set X) := by
    filter_upwards [hEq] with x hx
    apply propext
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨by simpa only [Set.mem_preimage,mem_singleton_iff,hx,show w x=a from h2] using h1,h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨by simpa only [Set.mem_preimage,mem_singleton_iff,hx,show w x=a from h2] using h1,h2⟩
  simp only [fiberLaw,Measure.smul_apply,Measure.restrict_apply' (hw (measurableSet_singleton a)),measure_congr hSets]

theorem conditional_obsEntropy_tail (Q : Measure X) (w : X→W) (hw : Measurable w)
    (v : X→Y) (hv : Measurable v)
    (P : Measure W) [IsProbabilityMeasure P] (R : Measure Y) [IsProbabilityMeasure R]
    (h : Q.map (fun x=>(w x,v x))=P.prod R)
    (g : X→B) (G : W→Y→B) (hG : ∀ a,Measurable (G a))
    (hEq : ∀ᵐ x ∂Q,g x=G (w x) (v x)) :
    (∑ a,obsWeight Q w a*obsEntropy (fiberLaw Q w a) g)=
      ∑ a,(P {a}).toReal*obsEntropy R (G a) := by
  apply Finset.sum_congr rfl
  intro a _
  have e : obsWeight Q w a=(P {a}).toReal := congrArg ENNReal.toReal (weight_prefix_eq Q w hw v hv P R h a)
  rw [e]
  by_cases ha : P {a}=0
  · rw [ha,ENNReal.toReal_zero,zero_mul,zero_mul]
  · rw [fiber_obsEntropy_eq Q w hw v hv P R h g G hG hEq a ha]

end MultiplicativeConvolutions.IndependentObservationFibers
