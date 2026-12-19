import ConditionalPowers.OriginalMixedStarPatch
import ConditionalPowers.OriginalStarCoincidences
import ConditionalPowers.OriginalStarCentreRanks
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function Filter Topology Metric
namespace ConditionalPowers.OriginalMixedStarGlobal
open OriginalMixedStarArms OriginalMixedStarRows OriginalMixedStarJet OriginalStarMotion OriginalStarRows OriginalChartStrictness PhysicalJointRows
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local instance completeY:CompleteSpace Y:=FiniteDimensional.complete ℝ Y
set_option maxHeartbeats 1600000 in
/-- Global almost-everywhere input for the pin Fourier step, proved now for genuine mixed rows. Input is the cited scalar source analytic test on connected balls, separate maximum-rank witnesses (possibly at different points), the attained dimension formula, and a genuine parameter restriction of the independent pin laws. No chosen open patch, generic pin, derivative family, chart, or transverse row is supplied. -/
theorem global_data {n:ℕ} {ι:Type*} [Countable ι] (m:Fin (n+1)→Measure X) [∀ i,IsFiniteMeasure (m i)]
    (ν:Measure (Fin (n+1)→X)) [IsFiniteMeasure ν] (ac:ν≪Measure.pi m) (ξ:Measure X) [IsFiniteMeasure ξ]
    (O:Set X) (oO:IsOpen O) (con:IsPreconnected O) (ne:O.Nonempty)
    (sourceNull:OriginalPinProductNull.familyNull ξ O) (pinNull:∀ i x r,0<r → OriginalPinProductNull.familyNull (m i) (ball x r))
    (G:X→Y) (mg:Measurable G) (an:AnalyticOnNhd ℝ G O) (T:Fin (n+1)→X≃ₜX) (Ta:∀ i z,AnalyticAt ℝ (T i) z)
    (arm:Fin (n+1)→Arm Y) (pin:∀ᵐ a ∂ν,∀ i,T i (a i)∈O)
    (V:ι→Submodule ℝ X) (whole:ι) (top':V whole=⊤) (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i)
    (t:ℝ) (big:((n+1:ℕ):ℝ)<t) (ed:FibreMeasure.exactLocal ((ξ.restrict O).map G) t) (source:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (V i)+h i)
    (dim:(X→L[ℝ](Fin (n+1)→ℝ))→ℝ) (joint:(X→L[ℝ](Option (Fin (n+1))→ℝ))→ℝ)
    (lo:∀ M i,dim M≤rk M (V i)+h i) (att:∀ M,∃ i,dim M=rk M (V i)+h i) (attJ:∀ M,∃ i,joint M=rk M (V i)+h i):
    let P:=matrix arm G (fun i=>T i)
    let D:=pinDer arm G (fun i=>T i)
    ∀ᵐ q ∂ν.prod (ξ.restrict O),∃ W:Set ((Fin (n+1)→X)×X),IsOpen W ∧ q∈W ∧ ContDiffOn ℝ 1 P W ∧ ContDiffOn ℝ 1 D W ∧
      (∀ b x,(b,x)∈W → HasFDerivAt (observe arm G (fun i=>T i) b) (P (b,x)) x) ∧
      (∀ b x,(b,x)∈W → HasFDerivAt (fun u=>P (u,x)) (D (b,x)) b) ∧
      (∀ᶠ z in 𝓝 q,Surjective (P z) ∧ ∀ i:Fin (n+1),∃ v:Fin (n+1)→X,row (D z v) i∉(P z).toLinearMap.dualMap.range ∧ ∀ j:Fin (n+1),j≠i → row (D z v) j=0) ∧
      dim ((EuclideanTailCap.supMap (n+1)).comp (P q))=n+1 ∧
      (∀ (ℓ:X→L[ℝ]ℝ) (w:X),P q w=0 → ℓ w≠0 → ((n+1:ℕ):ℝ)<joint (join ((EuclideanTailCap.supMap (n+1)).comp (P q)) ℓ)):=by
  classical
  intro P D
  let S:=OriginalStarCover.separated O G (fun i=>T i)
  have opS:IsOpen S:=OriginalStarCover.opened O oO G an.continuousOn (fun i=>T i) (fun i=>(T i).continuous)
  have full:∀ᵐ q ∂ν.prod (ξ.restrict O),q∈S:=OriginalStarCoincidences.full ν ξ O oO G mg _ (fun i=>(T i).continuous.measurable) t ((Nat.cast_nonneg (n+1)).trans_lt big) ed pin
  apply OriginalStarCover.local_ae _ S full
  intro q hq
  obtain ⟨r,hr,bc,pu,sep⟩:=OriginalStarCover.boxes O G (fun i=>T i) opS q hq
  let U:=fun i:Fin (n+1)=>ball (q.1 i) r
  let B:=ball q.2 r
  let W:=(univ.pi U)×ˢB
  have opW:IsOpen W:=(isOpen_set_pi finite_univ (fun _ _=>isOpen_ball)).prod isOpen_ball
  have src:=OriginalStarCentreRanks.centre ξ O oO ne sourceNull G an V h t source B bc
  obtain ⟨cp,cd,all⟩:=OriginalMixedStarPatch.patch m ξ U (fun _=>isOpen_ball) (fun _=>⟨_,mem_ball_self hr⟩) (fun i=>pinNull i _ r hr) O B oO con isOpen_ball bc G an T
    (fun i z _=>Ta i z) pu arm sep V whole top' h hw pos t big src dim joint lo att attJ
  refine ⟨W,opW,⟨fun _ _=>mem_ball_self hr,mem_ball_self hr⟩,?_⟩
  have small : (ν.prod (ξ.restrict O)).restrict W ≪ ((Measure.pi m).restrict (univ.pi U)).prod (ξ.restrict B):=by
    rw [show W= (univ.pi U)×ˢB from rfl,←Measure.prod_restrict,Measure.restrict_restrict_of_subset bc]
    exact (ac.restrict _).prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [small.ae_le all] with z hz
  refine ⟨W,opW,hz.1,cp,cd,?_,?_,hz.2⟩
  · intro b x hx;exact OriginalMixedStarRows.derivative arm G (fun i=>T i) b x (an x (bc hx.2)).differentiableAt
  · intro b x hx
    have j:=OriginalMixedStarJet.analytic arm G (fun i=>T i) (b,x) (fun i=>Ta i _) (fun i=>an _ (pu i ⟨_,hx.1 i (mem_univ _),rfl⟩)) (an _ (bc hx.2)) (fun i=>sep x hx.2 i _ (hx.1 i (mem_univ _)))
    exact OriginalMixedStarJet.actual arm G (fun i=>T i) _ j.1
#print axioms global_data
end ConditionalPowers.OriginalMixedStarGlobal
