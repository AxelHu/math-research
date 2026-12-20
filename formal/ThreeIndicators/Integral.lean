import ThreeIndicators.Regions

/-! The integral in the numerator is exactly the membership score. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {T U V : Set Ω} {x y z : ℝ}

def rootIntegral (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) : ℝ :=
  ∫ ω, Real.sqrt (T.indicator (fun _ => x^2) ω + U.indicator (fun _ => y^2) ω +
    V.indicator (fun _ => z^2) ω) ∂μ

omit [MeasurableSpace Ω] in
theorem integrand_eq (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (T U V : Set Ω) :
    (fun ω => Real.sqrt (T.indicator (fun _ => x^2) ω + U.indicator (fun _ => y^2) ω +
      V.indicator (fun _ => z^2) ω)) =
    (fun ω => (T \ (U ∪ V)).indicator (fun _ => x) ω +
      (U \ (V ∪ T)).indicator (fun _ => y) ω +
      (V \ (T ∪ U)).indicator (fun _ => z) ω +
      ((U ∩ V) \ T).indicator (fun _ => pairRoot y z) ω +
      ((V ∩ T) \ U).indicator (fun _ => pairRoot z x) ω +
      ((T ∩ U) \ V).indicator (fun _ => pairRoot x y) ω +
      (T ∩ U ∩ V).indicator (fun _ => tripleRoot x y z) ω) := by
  funext ω
  by_cases ht : ω ∈ T <;> by_cases hu : ω ∈ U <;> by_cases hv : ω ∈ V <;>
    simp [Set.indicator,ht,hu,hv,pairRoot,tripleRoot,Real.sqrt_sq hx.le,
      Real.sqrt_sq hy.le,Real.sqrt_sq hz.le,add_comm (z^2) (x^2)]

theorem integral_score (μ : Measure Ω) [IsFiniteMeasure μ] (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    rootIntegral μ x y z T U V = score x y z (regions μ T U V) := by
  have hi := (integrable_const (μ := μ) x).indicator (hT.diff (hU.union hV))
  have hj := (integrable_const (μ := μ) y).indicator (hU.diff (hV.union hT))
  have hk := (integrable_const (μ := μ) z).indicator (hV.diff (hT.union hU))
  have ha := (integrable_const (μ := μ) (pairRoot y z)).indicator ((hU.inter hV).diff hT)
  have hb := (integrable_const (μ := μ) (pairRoot z x)).indicator ((hV.inter hT).diff hU)
  have hc := (integrable_const (μ := μ) (pairRoot x y)).indicator ((hT.inter hU).diff hV)
  have ht := (integrable_const (μ := μ) (tripleRoot x y z)).indicator ((hT.inter hU).inter hV)
  have h₁ := integral_add hi hj
  have h₂ := integral_add (hi.add hj) hk
  have h₃ := integral_add ((hi.add hj).add hk) ha
  have h₄ := integral_add (((hi.add hj).add hk).add ha) hb
  have h₅ := integral_add ((((hi.add hj).add hk).add ha).add hb) hc
  have h₆ := integral_add (((((hi.add hj).add hk).add ha).add hb).add hc) ht
  simp only [Pi.add_apply] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [rootIntegral,integrand_eq hx hy hz,h₆,h₅,h₄,h₃,h₂,h₁,
    integral_indicator_const _ (hT.diff (hU.union hV)),
    integral_indicator_const _ (hU.diff (hV.union hT)),
    integral_indicator_const _ (hV.diff (hT.union hU)),
    integral_indicator_const _ ((hU.inter hV).diff hT),
    integral_indicator_const _ ((hV.inter hT).diff hU),
    integral_indicator_const _ ((hT.inter hU).diff hV),
    integral_indicator_const _ ((hT.inter hU).inter hV)]
  simp only [smul_eq_mul,score,regions]
  ring

end ThreeIndicators
