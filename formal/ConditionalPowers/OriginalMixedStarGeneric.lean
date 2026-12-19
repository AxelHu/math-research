import ConditionalPowers.OriginalMixedStarRows
import ConditionalPowers.OriginalSingleStarGeneric
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
namespace ConditionalPowers.OriginalMixedStarGeneric
open OriginalMixedStarArms OriginalMixedStarRows OriginalStarMotion OriginalStarRows OriginalStarPatchMotion OriginalChartStrictness PhysicalJointRows
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
/-- Fixed-centre genericity for the paper's actual mixed squared-length and dot-product star. No affine span or analyticity of a derived row is a hypothesis. Each independent pin may use a different analytic invertible change of source coordinates. -/
theorem generic {n:ℕ} {ι:Type*} [Countable ι] (μ:Fin (n+1)→Measure X) [∀ i,IsFiniteMeasure (μ i)] (U:Fin (n+1)→Set X)
    (op:∀ i,IsOpen (U i)) (ne:∀ i,(U i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (U i))
    (O:Set X) (oO:IsOpen O) (con:IsPreconnected O) (G:X→Y) (an:AnalyticOnNhd ℝ G O) (T:Fin (n+1)→X≃ₜX)
    (ana:∀ i,AnalyticOnNhd ℝ (T i) (U i)) (sub:∀ i,T i '' U i⊆O) (arm:Fin (n+1)→Arm Y)
    (x:X) (hx:x∈O) (sep:∀ i z,z∈U i → G x≠G (T i z))
    (V:ι→Submodule ℝ X) (whole:ι) (top':V whole=⊤) (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i)
    (t:ℝ) (big:((n+1:ℕ):ℝ)<t) (source:∀ i,t≤rk (fderiv ℝ G x) (V i)+h i)
    (dim:(X→L[ℝ](Fin (n+1)→ℝ))→ℝ) (joint:(X→L[ℝ](Option (Fin (n+1))→ℝ))→ℝ)
    (lo:∀ B i,dim B≤rk B (V i)+h i) (att:∀ B,∃ i,dim B=rk B (V i)+h i) (attJ:∀ B,∃ i,joint B=rk B (V i)+h i):
    let P:=fun a:Fin (n+1)→X=>rows arm G (fun i=>T i) a x
    ∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi U),Surjective (P a) ∧
      dim ((EuclideanTailCap.supMap (n+1)).comp (P a))=n+1 ∧
      (∀ (ℓ:X→L[ℝ]ℝ) (w:X),P a w=0 → ℓ w≠0 → ((n+1:ℕ):ℝ)<joint (join ((EuclideanTailCap.supMap (n+1)).comp (P a)) ℓ)) ∧
      ∀ i:Fin (n+1),∃ z:Fin (n+1)→X,row (fderiv ℝ P a z) i∉(P a).toLinearMap.dualMap.range ∧ ∀ j:Fin (n+1),j≠i → row (fderiv ℝ P a z) j=0:=by
  let W:=fun i z=>R (arm i) G x (T i z)
  have aR (i):AnalyticOnNhd ℝ (W i) (U i):=by
    intro z hz
    let B:X→X×X:=fun u=>(u,x)
    have aB:AnalyticAt ℝ B z:=analyticAt_id.prod analyticAt_const
    exact (OriginalMixedStarRows.analytic (arm i) G (T i) z x (ana i z hz) (an _ (sub i ⟨z,hz,rfl⟩)) (an _ hx) (sep i z hz)).comp (f:=B) aB
  apply OriginalSingleStarGeneric.generic μ U op ne null W aR (fderiv ℝ G x) V whole top' h hw pos t big source
  · intro i z _;exact row_mem (arm i) G x (T i z)
  · intro i B oB nB inc
    exact span (arm i) oO con oB nB (T i) ((image_mono inc).trans (sub i)) G an hx
  · exact lo
  · exact att
  · exact attJ
#print axioms generic
end ConditionalPowers.OriginalMixedStarGeneric
