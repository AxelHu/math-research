import ConditionalPowers.OriginalLocalTest
import ConditionalPowers.OriginalNeighborhoodWindows
import ConditionalPowers.OriginalWindowAnchor
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 450000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalStrictCoreTest
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

local instance kernelComplete {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open Real PhysicalJointRows
open RawBoundedMatrixChart

open Function WindowCell WindowLayer WindowIteration BandDeletion
variable {Z Y:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

open PhysicalSimilarityCriterion RealStopGeometry FirstGoodCylinders
private theorem jointMeas {U X' Z' V':Type*}
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [MeasurableSpace Z'] [BorelSpace Z'] [SecondCountableTopology Z']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MeasurableSpace V'] [BorelSpace V'] [MeasurableSpace X']
    (A:U→Z'→L[ℝ]V') (ha:Continuous A) (G:X'→Z') (hg:Measurable G):
    Measurable (fun z:U×X'=>A z.1 (G z.2)):=by
  have ev : Continuous (fun p:U×Z'=>A p.1 p.2) := (ha.comp continuous_fst).clm_apply continuous_snd
  have pair : Measurable (fun z:U×X'=>(z.1,G z.2)) := measurable_fst.prodMk (hg.comp measurable_snd)
  exact ev.measurable.comp pair

/-- Choose one common open neighborhood of the strict framed basepoint, then localize the parameter law and the source rectangle. Strictness is not assumed throughout the rectangle. -/
theorem test {b k q : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (e : (∀ i,T i)≃L[ℝ] F)

    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (hdim:k<Module.finrank ℝ F) (hq:1≤q) (hqb:q≤b)
    (H:Z→L[ℝ]Target k) (T':Z→L[ℝ]Y) (coord:∀ w,H w=0 → T' w=0 → w=0)
    (C:TubeGridLabels.E b→L[ℝ](Y→L[ℝ]Target k)) (hC:Surjective C)
    (D:Set (TubeGridLabels.E b×(F→L[ℝ]Z))) (hD:IsCompact D)
    (hRk:∀ z∈D,Module.finrank ℝ z.2.toLinearMap.range=q+k)
    (hsur:∀ z∈D,Surjective ((H+(C z.1).comp T').comp z.2))
    (core:Set (F→L[ℝ]Target k)) (compactCore:IsCompact core) (onto:∀ P∈core,Surjective P) (α:ℝ) (hα:0<α)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp e.toContinuousLinearMap))
    (full:∀ P∈core,dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap))=k)
    (strict:∀ P∈core,∀ v:F,‖v‖=1 → P v=0 →
      (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp e.toContinuousLinearMap))
    (hinv:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp G)=dim P)
    (hinvJ:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp G)=joint P) :
    let μ:=addressLaw p
    let ξ:=μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    let φ:=Classical.choose (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
    (∫ x,φ x)=1 ∧ ∃ O:Set (F→L[ℝ]Target k),IsOpen O ∧ core⊆O ∧
      ∀ (G:(∀ i,T i)→Z) (dG:(∀ i,T i)→(∀ i,T i)→L[ℝ]Z),Measurable G →
      ∀ (v:Rect Letters) (A':Set (TubeGridLabels.E b)) (r K:ℝ),0<r → 0≤K →
      (∀ a∈A',∀ z∈rectangle v,∀ y∈ball (eval code z) r,
        HasFDerivAt (fun x=>(H+(C a).comp T') (G x)) ((H+(C a).comp T').comp (dG y)) y) →
      (∀ a∈A',∀ z∈rectangle v,∀ y∈ball (eval code z) r,
        ‖(H+(C a).comp T').comp (dG y)-(H+(C a).comp T').comp (dG (eval code z))‖≤K*‖y-eval code z‖) →
      (∀ a∈A',∀ z∈rectangle v,∀ B∈NormalizedWordOperator.frames L d pad,
        let J:=(dG (eval code z)).comp (B.comp e.symm.toContinuousLinearMap)
        (a,J)∈D ∧ ((H+(C a).comp T').comp J)∈O) →
      ∀ (ν:Measure (TubeGridLabels.E b)) [IsProbabilityMeasure ν] (z₀:TubeGridLabels.E b) (R':ℝ),0≤R' →
      (∀ᵐ a ∂ν,a∈closedBall z₀ R') → ∀ C₀ γ:ℝ,α<γ/2 →
      (∀ x r,0<r → r≤1 → ν.real (ball x r)≤C₀*r^(((b-q:ℕ):ℝ)+γ)) → ν A'ᶜ=0 →
      ∀ δ:ℝ,0<δ → ∀ᵐ a ∂ν,
      Test p (fun i a y=>b' i a+L i a y) code v (fun y=>(H+(C a).comp T') (G y)) d pad hmin hd φ δ:=by
  classical
  intro μ ξ grid gridJ
  let E':=TubeGridLabels.E b
  let φ:=Classical.choose (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
  change (∫ x,φ x)=1 ∧ _
  obtain ⟨g,unit,suppg,away,local'⟩:=Classical.choose_spec (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
  let Ω:Set (Target k):=closedBall 0 1 \ ball 0 (1/4)
  have compΩ:IsCompact Ω:=(isCompact_closedBall _ _).diff isOpen_ball
  have nonzero (θ:Target k) (hθ:θ∈Ω):θ≠0:=by rintro rfl;exact hθ.2 (mem_ball_self (by norm_num))
  have gg (θ:Target k) (hn:θ∉Ω):g θ=0:=by
    apply away;by_cases h:θ∈ball (0:Target k) (1/4)
    · exact Or.inl (by simpa only [mem_ball,dist_zero_right] using h)
    · exact Or.inr (lt_of_not_ge (fun hz=>hn ⟨by simpa only [mem_closedBall,dist_zero_right] using hz,h⟩))
  obtain ⟨O,o,cores,lookup⟩:=OriginalNeighborhoodWindows.windows hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e.toContinuousLinearMap 1 zero_le_one g suppg Ω compΩ.isClosed.measurableSet (fun _ h=>h.1) gg hdim hq hqb H T' coord C hC D hD hRk hsur compΩ nonzero core compactCore onto α hα dim joint hsc hscJ full strict hinv hinvJ grid gridJ
  refine ⟨unit,O,o,cores,?_⟩;intro G dG mG v A' r K hr' hK hdiff hlip belongs ν _ z₀ R' hR' supp C₀ γ hαγ frost carried
  obtain ⟨Lw,c₀,K₁,c₁,B₁,hLw,hc₀,hK₁,hc₁,hB₁,win⟩:=lookup ν z₀ R' hR' supp C₀ γ hαγ frost
  let F':=fun z:E'×(∀ i,T i)=>(H+(C z.1).comp T') (G z.2)
  let P:=fun (a:E') y=>(H+(C a).comp T').comp (dG y)
  have mF:Measurable F':=jointMeas (fun a:E'=>H+(C a).comp T') (continuous_const.add (C.continuous.clm_comp continuous_const)) G mG
  refine local' p v L b' code hE rec d pad hL bmin hmin hd R₀ hR₀ hr ν A' F' P mF K r hK hr' hdiff hlip ?_
  refine ⟨Lw,c₀,c₁,K₁,B₁,hLw,hc₀,hc₁,hK₁,hB₁,?_⟩;intro S hS
  obtain ⟨a,B,_,valid',wt,dec,l,est⟩:=win S hS
  refine ⟨a,B,dec,wt,l,?_⟩;intro i hi j hj
  have vv:=valid' i hi j hj
  refine ⟨vv.2.1,OriginalWindowAnchor.carried ν a B A' dec carried i hi j hj vv.1,?_⟩
  intro z hz B' hB'
  by_cases null:(a i).law j=0
  · simp [null]
  obtain ⟨a₀,ha,hcell⟩:=OriginalWindowAnchor.anchor ν a B A' dec carried S α i hi (valid' i hi) j hj null
  let J:=(dG (eval code z)).comp (B'.comp e.symm.toContinuousLinearMap)
  have hh:=est i hi j hj (a₀,J) (belongs a₀ ha z hz B' hB').1 (belongs a₀ ha z hz B' hB').2 hcell
  have eq (x:E'):(((H+(C x).comp T').comp J) ∘ e.toContinuousLinearMap)=((P x (eval code z)).comp B':(∀ i,T i)→(Target k)):=by
    funext y;change (H+(C x).comp T') (dG (eval code z) (B' (e.symm (e y))))=_
    rw [e.symm_apply_apply];rfl
  simpa only [eq] using hh
#print axioms test
end ConditionalPowers.OriginalStrictCoreTest
