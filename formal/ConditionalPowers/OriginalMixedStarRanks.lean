import ConditionalPowers.OriginalMixedStarGeneric
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
namespace ConditionalPowers.OriginalMixedStarRanks
open OriginalMixedStarArms OriginalMixedStarRows OriginalStarMotion OriginalStarPatchMotion OriginalChartStrictness
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
theorem ranks {s:ℕ} {ι:Type*} [Countable ι] (μ:Fin s→Measure X) [∀ i,IsFiniteMeasure (μ i)] (U:Fin s→Set X)
    (op:∀ i,IsOpen (U i)) (ne:∀ i,(U i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (U i))
    (O:Set X) (oO:IsOpen O) (con:IsPreconnected O) (G:X→Y) (an:AnalyticOnNhd ℝ G O) (T:Fin s→X≃ₜX)
    (ana:∀ i,AnalyticOnNhd ℝ (T i) (U i)) (sub:∀ i,T i '' U i⊆O) (arm:Fin s→Arm Y) (V:ι→Submodule ℝ X)
    (x:X) (hx:x∈O) (sep:∀ i z,z∈U i → G x≠G (T i z)):
    ∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi U),∀ i,rk (rows arm G (fun j=>T j) a x) (V i)=min s (rk (fderiv ℝ G x) (V i)):=by
  let W:=fun i z=>R (arm i) G x (T i z)
  have aR (i):AnalyticOnNhd ℝ (W i) (U i):=by
    intro z hz
    let B:X→X×X:=fun u=>(u,x)
    have aB:AnalyticAt ℝ B z:=analyticAt_id.prod analyticAt_const
    exact (OriginalMixedStarRows.analytic (arm i) G (T i) z x (ana i z hz) (an _ (sub i ⟨z,hz,rfl⟩)) (an _ hx) (sep i z hz)).comp (f:=B) aB
  apply OriginalStarRankTests.simultaneous μ U op ne null W aR (fderiv ℝ G x) V
  · intro i z _;exact row_mem (arm i) G x (T i z)
  · intro i;exact span (arm i) oO con (op i) (ne i) (T i) (sub i) G an hx
#print axioms ranks
end ConditionalPowers.OriginalMixedStarRanks
