import CutOverlaps.HistoryRouteCredit
import CutOverlaps.BookPrice
import CutOverlaps.AngleAtoms

/-! Taking the actual law of the finite record as the prior allows zero
masses. Its entropy enters once for the entire marker family. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}
variable {E J : Type*} {s : ℕ}
open Dictionary
variable [Fintype Ω] [MeasurableSingletonClass Ω] [Finite X]

omit [Finite X] in
theorem mapped_price (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X)
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    (∫ w, bits ((μ.map x).real {x w}) ∂μ) = Dictionary.price μ x := by
  have mx : Measurable x := measurable_of_finite _
  rw [Dictionary.price,entropy,setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [score,pointCost,pair,blank_at,univ_inter,probReal_univ,bits,
    Real.log_one,neg_zero,zero_div,sub_zero]
  rw [measureReal_def,measureReal_def,Measure.map_apply mx (measurableSet_singleton _)]
  rfl

variable {e : E → ℕ → X → X → Prop} {R : E → X → J}
    {i : Ω → Fin s} {x : Ω → X} {c : Ω → E}

theorem posterior (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fair : Uniform μ i (fun w => (c w,x w)))
    (loop : ∀ a j, j < s → ∀ y, e a j y y)
    (decoder : ∀ a, Endpoints (e a) (R a) s)
    (report : ∀ w v, v ∈ P.atPoint w →
      i v = i w ∧ c v = c w ∧ e (c w) (i w) (x v) (x w))
    (label : ∀ w v, v ∈ P.atPoint w → R (c w) (x w) = R (c w) (x v) → v ∈ Y.atPoint w) :
    s * entropy μ univ Y P ≤ Dictionary.price μ x := by
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have mx : Measurable x := measurable_of_finite _
  letI := Measure.isProbabilityMeasure_map mx.aemeasurable (μ := μ)
  rw [←mapped_price μ x]
  refine credit (μ.map x) ?_ fair loop decoder report label
  filter_upwards [Angles.live_ae μ (Dictionary.label x)] with w h
  rw [measureReal_def,Measure.map_apply mx (measurableSet_singleton _)]
  exact h

theorem choices [Fintype J] [Nonempty J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → J) : Dictionary.price μ x ≤ Real.log (Fintype.card J) / Real.log 2 := by
  have cover (w : Ω) : ∃ j, x w = id j := ⟨x w,rfl⟩
  refine ((encoded _ cover).price μ Fintype.card_pos MeasurableSet.univ).trans_eq ?_
  rw [probReal_univ,one_mul,bits,one_div,Real.log_inv,neg_neg]

end CutOverlaps.History.Route
