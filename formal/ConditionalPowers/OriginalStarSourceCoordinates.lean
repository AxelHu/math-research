import ConditionalPowers.OriginalMixedStarJet
import ConditionalPowers.OriginalChartStrictness
import Mathlib.Tactic
noncomputable section
open Set Filter Function Topology
namespace ConditionalPowers.OriginalStarSourceCoordinates
open OriginalStarRows OriginalStarMotion PhysicalJointRows
variable {B C F H:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- A Fourier input at a point in arbitrary original pin and centre coordinates. The central linear operator always acts in the chosen Hilbert model. -/
def At {s:ℕ} (e:C≃L[ℝ]F) (f:B→C→V s) (P:B×C→F→L[ℝ]V s) (D:B×C→B→L[ℝ](F→L[ℝ]V s))
    (dim:(C→L[ℝ](Fin s→ℝ))→ℝ) (joint:(C→L[ℝ](Option (Fin s)→ℝ))→ℝ) (q:B×C):Prop:=
    ∃ U:Set (B×C), IsOpen U ∧ q∈U ∧ ContDiffOn ℝ 1 P U ∧ ContDiffOn ℝ 1 D U ∧
      (∀ b x,(b,x)∈U → HasFDerivAt (f b) ((P (b,x)).comp e.toContinuousLinearMap) x) ∧
      (∀ b x,(b,x)∈U → HasFDerivAt (fun a=>P (a,x)) (D (b,x)) b) ∧
      (∀ᶠ z in 𝓝 q,Surjective (P z) ∧ ∀ i:Fin s,∃ v:B,row (D z v) i∉(P z).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D z v) j=0) ∧
      dim ((EuclideanTailCap.supMap s).comp ((P q).comp e.toContinuousLinearMap))=s ∧
      (∀ (ℓ:F→L[ℝ]ℝ) (w:F),P q w=0 → ℓ w≠0 → (s:ℝ)<joint ((join ((EuclideanTailCap.supMap s).comp (P q)) ℓ).comp e.toContinuousLinearMap))
set_option maxHeartbeats 900000 in
/-- Pull the actual star patch back along both source equivalences. Isolated pin motion is pulled back by the INVERSE of the pin equivalence, whereas the derivative is precomposed forwards. No Euclidean norm is silently placed on a sup-norm product. -/
theorem transport {s:ℕ} (A:B≃L[ℝ]H) (e:C≃L[ℝ]F) (f:H→F→V s) (P:H×F→F→L[ℝ]V s) (D:H×F→H→L[ℝ](F→L[ℝ]V s))
    (dim:(C→L[ℝ](Fin s→ℝ))→ℝ) (joint:(C→L[ℝ](Option (Fin s)→ℝ))→ℝ) (q:B×C)
    (h:At (ContinuousLinearEquiv.refl ℝ F) f P D (fun M=>dim (M.comp e.toContinuousLinearMap)) (fun M=>joint (M.comp e.toContinuousLinearMap)) (A q.1,e q.2)):
    At e (fun b x=>f (A b) (e x)) (fun z=>P (A z.1,e z.2)) (fun z=>(D (A z.1,e z.2)).comp A.toContinuousLinearMap) dim joint q:=by
  letI : NormedAddCommGroup (F→L[ℝ]V s):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (H→L[ℝ](F→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (B→L[ℝ](F→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨W,op,inside,cp,cd,df,dp,motion,fu,st⟩:=h
  let R:B×C→L[ℝ](H×F):=(A.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B C)).prod (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ B C))
  let S:=(ContinuousLinearMap.compL ℝ B H (F→L[ℝ]V s)).flip A.toContinuousLinearMap
  have eq:∀ z:B×C,R z=(A z.1,e z.2):=fun _=>rfl
  have sub:MapsTo R (R ⁻¹' W) W:=fun _ hz=>hz
  refine ⟨R ⁻¹' W,op.preimage R.continuous,inside,cp.comp R.contDiff.contDiffOn sub,?_,?_,?_,?_,?_,?_⟩
  · exact S.contDiff.comp_contDiffOn (cd.comp R.contDiff.contDiffOn sub)
  · intro b x hx
    simpa using (df (A b) (e x) hx).comp x e.toContinuousLinearMap.hasFDerivAt
  · intro b x hx
    exact (dp (A b) (e x) hx).comp b A.toContinuousLinearMap.hasFDerivAt
  · have near:=R.continuous.continuousAt (x:=q) |>.tendsto
    filter_upwards [near.eventually motion] with z hz
    refine ⟨hz.1,fun i=>?_⟩
    obtain ⟨v,v1,v2⟩:=hz.2 i
    exact ⟨A.symm v,by simpa using v1,fun j ne=>by simpa using v2 j ne⟩
  · simpa [ContinuousLinearMap.comp_assoc] using fu
  · simpa using st
#print axioms transport
end ConditionalPowers.OriginalStarSourceCoordinates
