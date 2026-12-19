import ConditionalPowers.OriginalTangentNull
import ConditionalPowers.OriginalAnalyticStrata
import Mathlib.MeasureTheory.Measure.Regular
noncomputable section
open Set MeasureTheory Function
namespace ConditionalPowers.OriginalAnalyticNull
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem regular {μ:Measure X} [Measure.InnerRegular μ] {R H:ℝ} (hr:0<R) (hp:0<H)
    (fine:OriginalTangentNull.Fine μ R H) (slabs:PinSlab.HasSlabs μ)
    {U:Set X} (ou:IsOpen U) {f:X→Y} (an:AnalyticOnNhd ℝ f U) :
    μ {x∈U|f x=0 ∧ fderiv ℝ f x≠0}=0:=by
  let S:={x∈U|f x=0 ∧ fderiv ℝ f x≠0}
  have xopen:IsOpen (U ∩ f ⁻¹' ({0}:Set Y)ᶜ):=an.continuousOn.isOpen_inter_preimage ou isClosed_singleton.isOpen_compl
  have dopen:IsOpen (U ∩ (fderiv ℝ f) ⁻¹' ({0}:Set (X→L[ℝ]Y))ᶜ):=(an.fderiv_of_isOpen ou).continuousOn.isOpen_inter_preimage ou isClosed_singleton.isOpen_compl
  have eq:S=(U ∩ (fderiv ℝ f) ⁻¹' ({0}:Set (X→L[ℝ]Y))ᶜ)\(U ∩ f ⁻¹' ({0}:Set Y)ᶜ):=by ext x;simp [S];tauto
  have mS:MeasurableSet S:=eq ▸ (dopen.measurableSet.diff xopen.measurableSet)
  change μ S=0
  rw [mS.measure_eq_iSup_isCompact μ]
  apply le_antisymm _ (zero_le _)
  refine iSup_le fun K=>iSup_le fun sub=>iSup_le fun cp=>le_of_eq ?_
  apply OriginalTangentNull.compact hr hp fine slabs cp (fun x hx=>(sub hx).2.1)
  intro x hx;exact ⟨_,(an x (sub hx).1).hasStrictFDerivAt,(sub hx).2.2⟩
/-- Nonzero analytic scalars cannot vanish on positive original mass, even though the original measure can be singular to Lebesgue measure. -/
theorem ae {μ:Measure X} [Measure.InnerRegular μ] {R H:ℝ} (hr:0<R) (hp:0<H)
    (fine:OriginalTangentNull.Fine μ R H) (slabs:PinSlab.HasSlabs μ)
    {U:Set X} (ou:IsOpen U) (conn:IsPreconnected U) {f:X→ℝ} (an:AnalyticOnNhd ℝ f U)
    (nontriv:∃ z∈U,f z≠0):∀ᵐ x ∂μ.restrict U,f x≠0:=by
  have h:μ {x∈U|f x=0}=0:=measure_mono_null (OriginalAnalyticStrata.cover conn an nontriv)
    (measure_iUnion_null fun n=>regular hr hp fine slabs ou (an.iteratedFDeriv n))
  apply (ae_restrict_iff' ou.measurableSet).mpr;rw [ae_iff];simpa using h
#print axioms regular
#print axioms ae
end ConditionalPowers.OriginalAnalyticNull
