import ConditionalPowers.OriginalLengthStarMotion
import ConditionalPowers.OriginalStarSourceCoordinates
import ConditionalPowers.OriginalStarCover
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
namespace ConditionalPowers.OriginalLengthStarPatch
open OriginalMixedStarArms OriginalMixedStarEdges OriginalMixedStarJet OriginalMixedStarRows OriginalLengthStarRows OriginalLengthStarJet
open OriginalStarMotion OriginalStarRows OriginalChartStrictness PhysicalJointRows OriginalStarSourceCoordinates OriginalMixedStarMaps
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
set_option maxHeartbeats 1800000 in
/-- Local Fourier input after unsquaring. The earlier witness neighborhood may reach collisions; intersect it with the true open separated set. No bounded inverse of the square root near zero is assumed. -/
theorem lift {ι:Type*} {s:ℕ} (E:Fin s→Edge Y) (O:Set X) (op:IsOpen O) (G:X→Y) (an:AnalyticOnNhd ℝ G O) (T:Fin s→X→X) (ta:∀ i z,AnalyticAt ℝ (T i) z)
    (U:ι→Submodule ℝ X) (h:ι→ℝ) (D:(X→L[ℝ](Fin s→ℝ))→ℝ) (J:(X→L[ℝ](Option (Fin s)→ℝ))→ℝ)
    (low:∀ M i,D M≤rk M (U i)+h i) (att:∀ M,∃ i,D M=rk M (U i)+h i) (loJ:∀ M i,J M≤rk M (U i)+h i) (attJ:∀ M,∃ i,J M=rk M (U i)+h i)
    (q:(Fin s→X)×X) (sep:q∈OriginalStarCover.separated O G T)
    (good:At (ContinuousLinearEquiv.refl ℝ X) (observe (arm ∘ E) G T) (matrix (arm ∘ E) G T) (pinDer (arm ∘ E) G T) D J q):
    At (ContinuousLinearEquiv.refl ℝ X) (fun a x=>output E (pins G T a) (G x)) (mat E G T) (dp E G T) D J q:=by
  obtain ⟨W,ow,qw,_,_,_,_,mov,full,aug⟩:=good
  let H:=OriginalStarCover.separated O G T
  have oh:IsOpen H:=OriginalStarCover.opened O op G an.continuousOn T (fun i=>continuous_iff_continuousAt.mpr fun x=>(ta i x).continuousAt)
  have jet (z) (hz:z∈H):=(OriginalLengthStarJet.smooth E G T z (fun i=>ta i _) (fun i=>an _ (hz.2 i).1) (an _ hz.1) (fun i=>(hz.2 i).2))
  have hs:=OriginalLengthStarStrict.dim (matrix (arm ∘ E) G T q) (mat E G T q) (c E G T q) (fun i=>nonzero (E i) _ _ (sep.2 i).2) (fun _ _=>rfl) U h D J low att loJ attJ
  refine ⟨W∩H,ow.inter oh,⟨qw,sep⟩,(fun z hz=>((jet z hz.2).2.1.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)).contDiffWithinAt),(fun z hz=>(jet z hz.2).2.2.contDiffWithinAt),?_,?_,?_,?_,?_⟩
  · intro b x hx
    simpa using at_center E G T b x (an _ hx.2.1).differentiableAt (fun i=>(hx.2.2 i).2)
  · intro b x hx;exact at_pin E G T (b,x) ((jet _ hx.2).2.1.differentiableAt (by norm_num))
  · filter_upwards [mov,oh.mem_nhds sep] with z hmove hz
    exact OriginalLengthStarMotion.move E G T z (fun i=>ta i _) (fun i=>an _ (hz.2 i).1) (an _ hz.1) (fun i=>(hz.2 i).2) hmove.1 (fun i=>by obtain ⟨v,hv,_⟩:=hmove.2 i;exact ⟨v,hv⟩)
  · simpa using hs.1.trans (by simpa using full)
  · intro l w hw lw
    have all:=aug l w ((hs.2.1 w).mp hw) lw
    simpa [hs.2.2 l] using all
#print axioms lift
end ConditionalPowers.OriginalLengthStarPatch
