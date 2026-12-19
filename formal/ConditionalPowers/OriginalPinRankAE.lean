import ConditionalPowers.OriginalPinRankWitness
import ConditionalPowers.OriginalPinProductNull
import ConditionalPowers.OriginalAnalyticRank
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
namespace ConditionalPowers.OriginalPinRankAE
variable {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def assemble (n:ℕ):((Fin n)→(E→L[ℝ]ℝ))→ₗ[ℝ](E→L[ℝ](Fin n→ℝ)) where
  toFun v:=ContinuousLinearMap.pi v
  map_add' v w:=by ext x i;rfl
  map_smul' c v:=by ext x i;rfl
/-- Almost-sure equality in the actual star rank formula on prescribed
pin patches. It follows from affine spanning, separate analyticity and
the one-source scalar zero-set lemma for each law. -/
theorem rank {n:ℕ} (μ:Fin n→Measure X) [∀ i,IsFiniteMeasure (μ i)] (D:Fin n→Set X) (op:∀ i,IsOpen (D i))
    (ne:∀ i,(D i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (D i))
    (R:Fin n→X→E→L[ℝ]ℝ) (an:∀ i,AnalyticOnNhd ℝ (R i) (D i))
    (W:Submodule ℝ (Module.Dual ℝ E)) (sub:∀ i x,x∈D i → (R i x).toLinearMap∈W)
    (span:∀ i,W≤Submodule.span ℝ {f | ∃ z∈D i,∃ w∈D i,f=(R i z).toLinearMap-(R i w).toLinearMap}):
    let P:=fun a:Fin n→X=>ContinuousLinearMap.pi (fun i=>R i (a i))
    ∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi D),Module.finrank ℝ (P a).range=min n (Module.finrank ℝ W):=by
  intro P
  let Rs:=fun i a=>(R i a).toLinearMap
  obtain ⟨w,hw,hit⟩:=OriginalPinRankWitness.exists_rank Rs D W ne span
  have analytic:AnalyticOnNhd ℝ P (univ.pi D):=by
    intro a ha
    let M:((Fin n)→(E→L[ℝ]ℝ))→L[ℝ](E→L[ℝ](Fin n→ℝ)):=(assemble (E:=E) n).toContinuousLinearMap
    apply (M.analyticAt _).comp (f:=fun z:Fin n→X=>fun i=>R i (z i))
    exact analyticAt_pi_iff.mpr (fun i=>(an i (a i) (ha i (mem_univ _))).comp (f:=fun z:Fin n→X=>z i) ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt a))
  have h:=OriginalAnalyticRank.maximal (Measure.pi μ) (univ.pi D) (OriginalPinProductNull.finite n μ D op null) P analytic w hw
  filter_upwards [h,ae_restrict_mem (MeasurableSet.univ_pi (fun i=>(op i).measurableSet))] with a ha inD
  have l:min n (Module.finrank ℝ W)≤Module.finrank ℝ (P w).range:=by rw [min_comm];exact hit
  apply le_antisymm _ (l.trans ha)
  apply le_min
  · simpa using (Submodule.finrank_le (P a).range)
  · change Module.finrank ℝ (LinearMap.pi (fun i=>Rs i (a i))).range≤_
    rw [←OriginalPinRankWitness.span_rank]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact sub i _ (inD i (mem_univ _))))
#print axioms rank
end ConditionalPowers.OriginalPinRankAE
