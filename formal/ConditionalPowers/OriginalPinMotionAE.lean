import ConditionalPowers.OriginalPinMotionWitness
import ConditionalPowers.OriginalPinRankAE
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
namespace ConditionalPowers.OriginalPinMotionAE
variable {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- A single genuine direction per pin and open patch suffices: almost
every original product tuple simultaneously moves every pin row out
of the span of the actual star at that very tuple. -/
theorem motion {n:ℕ} (μ:Fin (n+1)→Measure X) [∀ i,IsFiniteMeasure (μ i)] (D:Fin (n+1)→Set X)
    (op:∀ i,IsOpen (D i)) (ne:∀ i,(D i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (D i))
    (R:Fin (n+1)→X→E→L[ℝ]ℝ) (an:∀ i,AnalyticOnNhd ℝ (R i) (D i)) (W:Submodule ℝ (E→L[ℝ]ℝ))
    (big:n+2≤Module.finrank ℝ W)
    (span:∀ j,W≤Submodule.span ℝ {v|∃ x∈D j,∃ y∈D j,v=R j x-R j y})
    (broad:∀ i,∀ B:Set X,IsOpen B → B.Nonempty → B⊆D i → ∀ v:E→L[ℝ]ℝ,∃ x∈B,R i x∉Submodule.span ℝ {v}):
    ∃ u:Fin (n+1)→X,∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi D),∀ i,
      (fderiv ℝ (R i) (a i) (u i)).toLinearMap∉Submodule.span ℝ (range (fun j=>(R j (a j)).toLinearMap)):=by
  classical
  choose a inD u witness using fun i=>OriginalPinMotionWitness.witness i D op ne R
    (fun x hx=>(an i x hx).differentiableAt) W big span (broad i)
  refine ⟨u,ae_all_iff.mpr ?_⟩;intro i
  let rs:=fun (b:Fin (n+1)→X)=>fun j=>R j (b j)
  let aug:=fun (b:Fin (n+1)→X)=>(Fin.cons (fderiv ℝ (R i) (b i) (u i)) (rs b):Fin (n+2)→(E→L[ℝ]ℝ))
  let P:=fun b=>ContinuousLinearMap.pi (aug b)
  let F:= (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ](E→L[ℝ]ℝ)).symm
  have hit:n+2≤Module.finrank ℝ (P (a i)).range:=by
    have li:LinearIndependent ℝ (aug (a i)):=linearIndependent_iff_card_le_finrank_span.mpr (by simpa using witness i)
    have li':=li.map' F.toLinearMap F.ker
    have lb:=linearIndependent_iff_card_le_finrank_span.mp li'
    rw [Fintype.card_fin] at lb
    change n+2≤Module.finrank ℝ (LinearMap.pi (fun j=>(aug (a i) j).toLinearMap)).range
    rw [←OriginalPinRankWitness.span_rank (fun j=>(aug (a i) j).toLinearMap)]
    exact lb
  have analytic:AnalyticOnNhd ℝ P (univ.pi D):=by
    intro b hb
    let M:((Fin (n+2))→(E→L[ℝ]ℝ))→L[ℝ](E→L[ℝ](Fin (n+2)→ℝ)):=(OriginalPinRankAE.assemble (E:=E) (n+2)).toContinuousLinearMap
    apply (M.analyticAt _).comp (f:=aug);apply analyticAt_pi_iff.mpr;intro j
    refine Fin.cases ?_ (fun l=>?_) j
    · let ev: (X→L[ℝ](E→L[ℝ]ℝ))→L[ℝ](E→L[ℝ]ℝ):=ContinuousLinearMap.apply ℝ (E→L[ℝ]ℝ) (u i)
      exact (ev.analyticAt _).comp ((an i|>.fderiv_of_isOpen (op i) (b i) (hb i (mem_univ _))).comp
        (f:=fun b:Fin (n+1)→X=>b i) ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt b))
    · exact (an l (b l) (hb l (mem_univ _))).comp (f:=fun b:Fin (n+1)→X=>b l) ((ContinuousLinearMap.proj (R:=ℝ) l).analyticAt b)
  have ae:=OriginalAnalyticRank.maximal (Measure.pi μ) (univ.pi D) (OriginalPinProductNull.finite _ μ D op null) P analytic (a i) (inD i)
  filter_upwards [ae] with b r
  intro bad
  have ub:=finrank_range_le_card (R:=ℝ) (fun j=>(R j (b j)).toLinearMap)
  rw [Fintype.card_fin] at ub
  have inc:Submodule.span ℝ (range (fun j=>(aug b j).toLinearMap))≤Submodule.span ℝ (range (fun j=>(R j (b j)).toLinearMap)):=by
    apply Submodule.span_le.mpr;rintro _ ⟨j,rfl⟩;refine Fin.cases ?_ (fun l=>?_) j
    · exact bad
    · exact Submodule.subset_span ⟨l,rfl⟩
  have dim:=Submodule.finrank_mono inc
  rw [OriginalPinRankWitness.span_rank] at dim
  have hr:n+2≤Module.finrank ℝ (P b).range:=hit.trans r
  change Module.finrank ℝ (P b).range≤_ at dim
  exact (by omega:¬ n+2≤n+1) ((hr.trans dim).trans ub)
#print axioms motion
end ConditionalPowers.OriginalPinMotionAE
