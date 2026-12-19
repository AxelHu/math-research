import ConditionalPowers.ComplexTransferBand
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.OriginalAffineBandScale
open LocalizedTail BandDeletion ComplexTransferBand
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
set_option backward.isDefEq.respectTransparency false in
/-- Translation and the scalar size of a genuine stopped image disappear
from its physical L1 band, except for replacing A by Ah. -/
theorem scale (g:V→ℂ) (hg:Measurable g) (μ:Measure V) [IsFiniteMeasure μ] (b:V) (a h:ℝ) (hh:0<h):
    bandNorm (dilated g a) (μ.map (fun x=>b+h • x))=bandNorm (dilated g (a*h)) μ := by
  let f:=smoothed (dilated g (a*h)) μ
  have hf:Measurable f:=smoothed_bounded_measurable _ (measurable_const.mul (hg.comp (measurable_const.smul measurable_id))) _
  have ht:Measurable (fun x:V=>b+h • x):=measurable_const.add (measurable_const.smul measurable_id)
  have eq (z:V):smoothed (dilated g a) (μ.map (fun x=>b+h • x)) z=dilated f h⁻¹ (z-b):=by
    change (∫ y,dilated g a (z-y) ∂μ.map (fun x=>b+h • x))=((h⁻¹^Module.finrank ℝ V:ℝ):ℂ)*(∫ y,dilated g (a*h) (h⁻¹ • (z-b)-y) ∂μ)
    have hm:Measurable fun y:V=>dilated g a (z-y):=measurable_const.mul (hg.comp (measurable_const.smul (measurable_const.sub measurable_id)))
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
    refine Eq.trans ?_ (integral_const_mul (μ:=μ) (((h⁻¹)^Module.finrank ℝ V:ℝ):ℂ) (fun y=>dilated g (a*h) (h⁻¹ • (z-b)-y)))
    apply integral_congr_ae;apply Filter.Eventually.of_forall;intro y
    have e:(a*h) • (h⁻¹ • (z-b)-y)=a • (z-(b+h • y)):=by
      rw [smul_sub,smul_smul,mul_assoc,mul_inv_cancel₀ hh.ne',mul_one,sub_add_eq_sub_sub]
      simp only [smul_sub,smul_smul]
    change dilated g a (z-(b+h • y))=(((h⁻¹)^Module.finrank ℝ V:ℝ):ℂ)*dilated g (a*h) (h⁻¹ • (z-b)-y)
    simp only [dilated,e];rw [←mul_assoc,←Complex.ofReal_mul,←mul_pow,show h⁻¹*(a*h)=a by field_simp]
  change (∫⁻ z,‖smoothed (dilated g a) (μ.map (fun x=>b+h • x)) z‖ₑ)=_
  simp_rw [eq,sub_eq_add_neg]
  exact (lintegral_add_right_eq_self (fun z:V=>‖dilated f h⁻¹ z‖ₑ) (-b)).trans (dilated_l1_eq _ hf (inv_pos.mpr hh))
#print axioms scale
end ConditionalPowers.OriginalAffineBandScale
