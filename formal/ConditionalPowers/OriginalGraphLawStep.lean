import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace ConditionalPowers.OriginalGraphLawStep
variable {X Y U V:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
/-- One original ordered-graph step. The new output depends on the actual old vertices, not just on their previous edge observations. The star laws need only have densities for almost every old tuple, not for every fibre of the old observation. -/
theorem append (μ:Measure X) (ν:Measure Y) (m:Measure U) (n:Measure V) [SFinite n]
    (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g)
    (old:μ.map f≪m) (vertical:∀ᵐ x ∂μ,ν.map (fun y=>g (x,y))≪n):
    (μ.prod ν).map (fun z=>(f z.1,g z))≪m.prod n:=by
  have mq:Measurable (fun z:X×Y=>(f z.1,g z)):=(mf.comp measurable_fst).prodMk mg
  have q:Measure.QuasiMeasurePreserving f μ m:=⟨mf,old⟩
  apply Measure.AbsolutelyContinuous.mk
  intro B hB zero
  rw [Measure.map_apply mq hB]
  apply Measure.measure_prod_null_of_ae_null (hB.preimage mq)
  have slices:=Measure.measure_ae_null_of_prod_null zero
  have base:∀ᵐ x ∂μ,n (Prod.mk (f x) ⁻¹' B)=0:=q.ae slices
  filter_upwards [base,vertical] with x hx ac
  have hz:=ac hx
  have m':Measurable (fun y=>g (x,y)):=mg.comp measurable_prodMk_left
  rw [Measure.map_apply m' (hB.preimage measurable_prodMk_left)] at hz
  exact hz
#print axioms append
end ConditionalPowers.OriginalGraphLawStep
