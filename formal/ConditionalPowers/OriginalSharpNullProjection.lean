import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal Pointwise
namespace ConditionalPowers.OriginalSharpNullProjection
variable {E X:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- The inverse image of a Lebesgue-null subset under a nonzero real
functional is null for the actual ambient Haar volume. Translation and
Tonelli suffice; no choice of a disintegrating density is needed. -/
theorem scalar (L:E→L[ℝ]ℝ) (h:L≠0) (N:Set ℝ) (zero:volume N=0):volume (L ⁻¹' N)=0:=by
  classical
  obtain ⟨x,hx⟩:∃ x,L x≠0:=by by_contra! hn;apply h;ext z;exact hn z
  let v:=(L x)⁻¹ • x
  have lv:L v=1:=by dsimp only [v];rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]
  let S:=toMeasurable volume N
  have ms:MeasurableSet S:=measurableSet_toMeasurable ..
  have zs:volume S=0:=(measure_toMeasurable N).trans zero
  have ar:∀ᵐ t:ℝ, t∉S:=ae_iff.mpr (by simpa using zs)
  have all:∀ᵐ x:E,∀ᵐ t:ℝ,L x+t∉S:=ae_of_all _ fun x=>(measurePreserving_add_left volume (L x)).quasiMeasurePreserving.ae ar
  have swap:∀ᵐ t:ℝ,∀ᵐ x:E,L x+t∉S:=Measure.ae_ae_comm (p:=fun (x:E) (t:ℝ)=>L x+t∉S)
    (ms.compl.preimage ((L.measurable.comp measurable_fst).add measurable_snd)) |>.mp all
  obtain ⟨t,ht⟩:=swap.exists
  have back:∀ᵐ x:E,L (x+(-t) • v)+t∉S:=(measurePreserving_add_right volume ((-t) • v)).quasiMeasurePreserving.ae ht
  have a:∀ᵐ x:E,L x∉S:=by simpa only [map_add,map_smul,lv,smul_eq_mul,mul_one,add_assoc,neg_add_cancel,add_zero] using back
  apply measure_mono_null (preimage_mono (subset_toMeasurable volume N))
  simpa only [not_not,preimage] using (ae_iff.mp a)
/-- The cube need not be a literal product in orthonormal coordinates:
any set inside a subspace plus a null scalar factor projects to zero
volume whenever the subspace misses one output direction. -/
theorem null (P:X→L[ℝ]E) (V:Submodule ℝ X) (u:X) (N:Set ℝ) (zero:volume N=0) (Y:Set X)
    (sub:∀ x∈Y,∃ v∈V,∃ c∈N,x=v+c • u)
    (low:Module.finrank ℝ (P.comp V.subtypeL).range<Module.finrank ℝ E):
    volume (P '' Y)=0:=by
  let W:=(P.comp V.subtypeL).range
  have proper:W<⊤:=lt_top_iff_ne_top.mpr (by intro eq;change Module.finrank ℝ W<_ at low;rw [eq,finrank_top] at low;exact low.false)
  obtain ⟨f,ne,van⟩:=Submodule.exists_dual_map_eq_bot_of_lt_top proper (inferInstance:Module.Projective ℝ (E⧸W))
  let L:=f.toContinuousLinearMap
  have hL:L≠0:=by intro hz;apply ne;ext x;exact congrArg (fun g:E→L[ℝ]ℝ=>g x) hz
  let A:=(L (P u)) • N
  have za:volume A=0:=by dsimp only [A];rw [Measure.addHaar_smul,zero,mul_zero]
  apply measure_mono_null _ (scalar L hL A za)
  rintro _ ⟨x,hx,rfl⟩;obtain ⟨v,hv,c,hc,rfl⟩:=sub x hx
  have hmem:f (P v)∈W.map f:=⟨P v,⟨⟨v,hv⟩,rfl⟩,rfl⟩
  have hz:L (P v)=0:=by change f (P v)=0;rwa [van,Submodule.mem_bot] at hmem
  refine ⟨c,hc,?_⟩;change L (P u)*c=L (P (v+c • u));rw [map_add,map_smul,map_add,map_smul,hz,zero_add,smul_eq_mul,mul_comm]
#print axioms scalar
#print axioms null
end ConditionalPowers.OriginalSharpNullProjection
