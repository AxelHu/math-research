import ConditionalPowers.OriginalStarPatchMotion
import ConditionalPowers.OriginalChartStrictness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalStarRankTests
open OriginalStarPatchMotion OriginalStarMotion OriginalChartStrictness
variable {X E Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- The original affine span of each actual star row is enough for every countable source-plane test, simultaneously. Restrict the rows before computing their rank; the dimension of the restricted dual image is exactly the rank of the central differential on this subspace. -/
theorem simultaneous {ι:Type*} [Countable ι] {s:ℕ} (μ:Fin s→Measure X) [∀ i,IsFiniteMeasure (μ i)] (U:Fin s→Set X)
    (op:∀ i,IsOpen (U i)) (ne:∀ i,(U i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (U i))
    (R:Fin s→X→E→L[ℝ]ℝ) (an:∀ i,AnalyticOnNhd ℝ (R i) (U i)) (J:E→L[ℝ]Y) (tests:ι→Submodule ℝ E)
    (sub:∀ i x,x∈U i → (R i x).toLinearMap∈J.toLinearMap.dualMap.range)
    (span:∀ i,J.toLinearMap.dualMap.range≤Submodule.span ℝ {v|∃ x∈U i,∃ y∈U i,v=(R i x).toLinearMap-(R i y).toLinearMap}):
    let P:=fun a:Fin s→X=>pack s (fun j=>R j (a j))
    ∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi U),∀ i,rk (P a) (tests i)=min s (rk J (tests i)):=by
  classical
  intro P
  apply ae_all_iff.mpr;intro t
  let T:=tests t
  let L:=T.subtype.dualMap
  let R':=fun (j:Fin s) (x:X)=>(R j x).comp T.subtypeL
  let J':=J.comp T.subtypeL
  let W:=J.toLinearMap.dualMap.range.map L
  have weq:W=J'.toLinearMap.dualMap.range:=by change _=(J.toLinearMap.comp T.subtype).dualMap.range;rw [←LinearMap.dualMap_comp_dualMap,LinearMap.range_comp]
  have dim:Module.finrank ℝ W=rk J T:=by rw [weq,LinearMap.finrank_range_dualMap_eq_finrank_range];rfl
  letI : NormedAddCommGroup (T→L[ℝ]ℝ):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (T→L[ℝ]ℝ):=ContinuousLinearMap.toNormedSpace
  have an' (j:Fin s):AnalyticOnNhd ℝ (R' j) (U j):=by
    let M:=((ContinuousLinearMap.compL ℝ T E ℝ).flip T.subtypeL)
    exact fun x hx=>(M.analyticAt (R j x)).comp (an j x hx)
  have sub' (j:Fin s) (x:X) (hx:x∈U j):(R' j x).toLinearMap∈W:=⟨(R j x).toLinearMap,sub _ _ hx,rfl⟩
  have span' (j:Fin s):W≤Submodule.span ℝ {v|∃ x∈U j,∃ y∈U j,v=(R' j x).toLinearMap-(R' j y).toLinearMap}:=by
    apply (Submodule.map_mono (span j) (f:=L)).trans
    rw [Submodule.map_span];apply Submodule.span_mono
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩;exact ⟨x,hx,y,hy,rfl⟩
  have result:=OriginalPinRankAE.rank μ U op ne null R' an' W sub' span'
  filter_upwards [result] with a ha
  let B:=ContinuousLinearMap.pi (fun j=>R j (a j))
  have r:rk B T=Module.finrank ℝ (ContinuousLinearMap.pi (fun j=>R' j (a j))).range:=by
    change Module.finrank ℝ (B.comp T.subtypeL).range=_
    have eq:B.comp T.subtypeL=ContinuousLinearMap.pi (fun j=>R' j (a j)):=by ext x j;rfl
    rw [eq]
  change rk ((EuclideanSpace.equiv (Fin s) ℝ).symm.toContinuousLinearMap.comp B) T=_
  rw [OriginalChartStrictness.output B T (EuclideanSpace.equiv (Fin s) ℝ).symm,r]
  exact ha.trans (congrArg (min s) dim)
#print axioms simultaneous
end ConditionalPowers.OriginalStarRankTests
