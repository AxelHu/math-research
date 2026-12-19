import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.MutuallySingular
/-! The geometric half of the reverse cut. A full-measure low-dimensional support in the surviving inputs yields singularity after any surjective quotient, including when the quotient kernel has infinite Haar mass. -/
noncomputable section
namespace MultiplicativeConvolutions.QuotientNullLift
open Set MeasureTheory Module Filter Topology
open scoped ENNReal NNReal MeasureTheory
variable {X Y E F : Type*} [MeasurableSpace X] [MetricSpace Y] [SecondCountableTopology Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
theorem singular_of_small_factor (P : Measure X) (mE : Measure E) [mE.IsAddHaarMeasure]
    (mF : Measure F) [mF.IsAddHaarMeasure] (Q : E→ₗ[ℝ]F) (hQ : Function.Surjective Q)
    (G : X→E) (hG : AEMeasurable G P) (g : Y→F) (S : Set Y)
    (hd : dimH S<finrank ℝ F) (hl : ∀ x∈S,∃ K : ℝ≥0,∃ t∈𝓝[S] x,LipschitzOnWith K g t)
    (ha : ∀ᵐ x ∂P,Q (G x)∈g '' S) : P.map G ⟂ₘ mE:=by
  have hdim : dimH (g '' S)<finrank ℝ F:=(dimH_image_le_of_locally_lipschitzOn hl).trans_lt hd
  have hH : mF ≪ μH[(finrank ℝ F:ℝ)] := Measure.absolutelyContinuous_isAddHaarMeasure mF _
  have hH' : mF ≪ μH[((finrank ℝ F:ℝ≥0):ℝ)] := by simpa using hH
  have hz : mF (g '' S)=0:=measure_zero_of_dimH_lt (d:=(finrank ℝ F:ℝ≥0)) hH' (by simpa using hdim)
  let N:=toMeasurable mF (g '' S)
  have hN : MeasurableSet N:=measurableSet_toMeasurable _ _
  have hNm : mF N=0:=(measure_toMeasurable _).trans hz
  have hzero : ∀ᵐ y ∂mF,y∈Nᶜ:=ae_iff.mpr (by simpa using hNm)
  have ht:= (ae_comp_linearMap_mem_iff Q mE mF hQ hN.compl).mpr hzero
  have hQm:=Q.continuous_of_finiteDimensional.measurable
  refine ⟨(Q ⁻¹' N)ᶜ,(hQm hN).compl,?_,?_⟩
  · rw [Measure.map_apply_of_aemeasurable hG (hQm hN).compl]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with x hx
    exact not_not_intro (subset_toMeasurable mF _ hx)
  · rw [compl_compl]
    exact measure_eq_zero_iff_ae_notMem.mpr ht
end MultiplicativeConvolutions.QuotientNullLift
