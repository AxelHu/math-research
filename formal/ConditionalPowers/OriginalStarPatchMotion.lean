import ConditionalPowers.OriginalPinMotionAE
import ConditionalPowers.OriginalStarRows
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalStarPatchMotion
open OriginalStarMotion OriginalStarRows
variable {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def pack (s:ℕ):((Fin s)→(E→L[ℝ]ℝ))→L[ℝ](E→L[ℝ]V s):=
  ((ContinuousLinearMap.compL ℝ E (Fin s→ℝ) (V s)) (EuclideanSpace.equiv (Fin s) ℝ).symm.toContinuousLinearMap).comp
    (OriginalPinRankAE.assemble s).toContinuousLinearMap
theorem get {s:ℕ} (v:Fin s→E→L[ℝ]ℝ) (j:Fin s):row (pack s v) j=(v j).toLinearMap:=by
  ext x;rfl
theorem dual {s:ℕ} (v:Fin s→E→L[ℝ]ℝ):(pack s v).toLinearMap.dualMap.range=Submodule.span ℝ (range (fun j=>(v j).toLinearMap)):=by
  let L:=LinearMap.pi (fun j=>(v j).toLinearMap)
  have ker:(pack s v).ker=L.ker:=by
    ext x;change (EuclideanSpace.equiv (Fin s) ℝ).symm (L x)=0 ↔ L x=0
    exact (EuclideanSpace.equiv (Fin s) ℝ).symm.map_eq_zero_iff
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,ker,←LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  let b:=(Pi.basisFun ℝ (Fin s)).dualBasis
  have id' (j:Fin s):L.dualMap (b j)=(v j).toLinearMap:=by ext x;change (Pi.basisFun ℝ (Fin s)).dualBasis j (L x)=_;simp [L]
  rw [←Submodule.map_top,←b.span_eq,Submodule.map_span,←Set.range_comp]
  congr 2;exact funext id'
/-- Pin-wise motion for the actual differential of the Euclidean row
observation. The only geometric span assumption is affine spanning on
all nonempty subpatches. Isolated tangent coordinates are constructed. -/
theorem actual {n:ℕ} (μ:Fin (n+1)→Measure X) [∀ i,IsFiniteMeasure (μ i)] (D:Fin (n+1)→Set X)
    (op:∀ i,IsOpen (D i)) (ne:∀ i,(D i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (D i))
    (R:Fin (n+1)→X→E→L[ℝ]ℝ) (an:∀ i,AnalyticOnNhd ℝ (R i) (D i)) (W:Submodule ℝ (E→L[ℝ]ℝ))
    (big:n+2≤Module.finrank ℝ W)
    (span:∀ j,∀ B:Set X,IsOpen B → B.Nonempty → B⊆D j → W≤Submodule.span ℝ {v|∃ x∈B,∃ y∈B,v=R j x-R j y}):
    let P:=fun a:Fin (n+1)→X=>pack (n+1) (fun j=>R j (a j))
    ∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi D),∀ i:Fin (n+1),∃ z:Fin (n+1)→X,
      row (fderiv ℝ P a z) i∉(P a).toLinearMap.dualMap.range ∧ ∀ j:Fin (n+1),j≠i → row (fderiv ℝ P a z) j=0:=by
  classical
  intro P
  have broad (i:Fin (n+1)) (B:Set X) (o:IsOpen B) (h:B.Nonempty) (sub:B⊆D i) (v:E→L[ℝ]ℝ):∃ x∈B,R i x∉Submodule.span ℝ {v}:=by
    by_contra! all
    have le:W≤Submodule.span ℝ {v}:=(span i B o h sub).trans (Submodule.span_le.mpr (by
      rintro _ ⟨x,hx,y,hy,rfl⟩;exact Submodule.sub_mem _ (all x hx) (all y hy)))
    have b:=Submodule.finrank_mono le
    have ub:Module.finrank ℝ (Submodule.span ℝ {v})≤1:=by simpa using finrank_span_le_card (R:=ℝ) ({v}:Set (E→L[ℝ]ℝ))
    omega
  obtain ⟨u,ae⟩:=OriginalPinMotionAE.motion μ D op ne null R an W big (fun i=>span i (D i) (op i) (ne i) Subset.rfl) broad
  filter_upwards [ae,ae_restrict_mem (MeasurableSet.univ_pi (fun i=>(op i).measurableSet))] with a ha inD
  let der:=ContinuousLinearMap.pi (fun j=>(fderiv ℝ (R j) (a j)).comp (ContinuousLinearMap.proj (R:=ℝ) j))
  have rows:HasFDerivAt (fun b:Fin (n+1)→X=>fun j=>R j (b j)) der a:=hasFDerivAt_pi.mpr
    (fun j=>(an j (a j) (inD j (mem_univ _))).differentiableAt.hasFDerivAt.comp a (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>X) j).hasFDerivAt)
  have diff:fderiv ℝ P a=(pack (n+1)).comp der:=((pack (n+1)).hasFDerivAt.comp a rows).fderiv
  intro i
  let z:Fin (n+1)→X:=Pi.single i (u i)
  refine ⟨z,?_,?_⟩
  · rw [diff,ContinuousLinearMap.comp_apply,get];change (fderiv ℝ (R i) (a i) (z i)).toLinearMap∉(pack _ _).toLinearMap.dualMap.range
    rw [dual];simpa [z] using ha i
  · intro j neq;rw [diff,ContinuousLinearMap.comp_apply,get];change (fderiv ℝ (R j) (a j) (z j)).toLinearMap=0
    simp [z,Pi.single_eq_of_ne neq]
#print axioms dual
#print axioms actual
end ConditionalPowers.OriginalStarPatchMotion
