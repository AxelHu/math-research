import ConditionalPowers.OriginalOpenRectangles
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic
noncomputable section
open Set Metric Filter Function Topology
namespace ConditionalPowers.OriginalSmoothPatch
open TransferStops FirstGoodCylinders
variable {I:Type*} {B:I→Type*} [∀ i,TopologicalSpace (B i)]
    {A X Z V:Type*} [PseudoMetricSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- On a smaller true prefix and open parameter ball, the original C²
readout gives the same Taylor constant for every point of every word,
including points off the coded support within a fixed radius. -/
theorem shrink (Q:A→Z→L[ℝ]V) (cq:Continuous Q) (G:X→Z) (U:Set X) (ou:IsOpen U)
    (cG:ContDiffOn ℝ 2 G U) (E:Addr B→X) (ce:Continuous E) (z:Addr B) (hz:E z∈U)
    (a:A) (δ:ℝ) (hδ:0<δ):
    ∃ (v:Rect B) (A':Set A) (r K:ℝ),IsOpen A' ∧ a∈A' ∧ A'⊆closedBall a δ ∧
    z∈rectangle v ∧ rectangle v⊆E ⁻¹' (U∩closedBall (E z) δ) ∧ 0<r ∧ 0≤K ∧
    (∀ b∈A',∀ w∈rectangle v,∀ y∈ball (E w) r,HasFDerivAt (fun t=>Q b (G t)) ((Q b).comp (fderiv ℝ G y)) y) ∧
    (∀ b∈A',∀ w∈rectangle v,∀ y∈ball (E w) r,‖(Q b).comp (fderiv ℝ G y)-(Q b).comp (fderiv ℝ G (E w))‖≤K*‖y-E w‖):=by
  have cd:ContDiffOn ℝ 1 (fderiv ℝ G) U:=cG.fderiv_of_isOpen ou (by norm_num)
  obtain ⟨L,W,near,lip⟩:=((cd _ hz).contDiffAt (ou.mem_nhds hz)).exists_lipschitzOnWith
  obtain ⟨s,hs,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem near (ou.mem_nhds hz))
  let r:=min (s/3) δ
  have hr:0<r:=lt_min (by positivity) hδ
  let A':=ball a δ∩{b|‖Q b‖<‖Q a‖+1}
  have openA:IsOpen A':=isOpen_ball.inter (isOpen_lt cq.norm continuous_const)
  obtain ⟨n,hn,word⟩:=OriginalOpenRectangles.shrink z (E ⁻¹' ball (E z) r) (isOpen_ball.preimage ce) (mem_ball_self hr)
  let v:=OriginalOpenRectangles.atDepth z n
  have near' (w:Addr B) (hw:w∈rectangle v):E w∈ball (E z) r:=word hw
  have interior' (w:Addr B) (hw:w∈rectangle v):E w∈W∩U:=sub ((ball_subset_ball (show r≤s from (min_le_left _ _).trans (by linarith))) (near' w hw))
  have tube (w:Addr B) (hw:w∈rectangle v) (y:X) (hy:y∈ball (E w) r):y∈W∩U:=by
    apply sub;apply (dist_triangle y (E w) (E z)).trans_lt
    have d1:=mem_ball.mp hy;have d2:=mem_ball.mp (near' w hw);have h:r≤s/3:=min_le_left _ _
    linarith
  refine ⟨v,A',r,(‖Q a‖+1)*L,openA,⟨mem_ball_self hδ,by simp⟩,(fun _ h=>ball_subset_closedBall h.1),hn,?_,hr,by positivity,?_,?_⟩
  · intro w hw;exact ⟨(interior' w hw).2,closedBall_subset_closedBall (min_le_right _ _) (ball_subset_closedBall (near' w hw))⟩
  · intro b _ w hw y hy
    have h: DifferentiableAt ℝ G y:=((cG y (tube w hw y hy).2).contDiffAt (ou.mem_nhds (tube w hw y hy).2)).differentiableAt (by norm_num)
    exact (Q b).hasFDerivAt.comp y h.hasFDerivAt
  · intro b hb w hw y hy
    have d:=lip.dist_le_mul y (tube w hw y hy).1 (E w) (interior' w hw).1
    rw [dist_eq_norm,dist_eq_norm] at d
    have e:(Q b).comp (fderiv ℝ G y)-(Q b).comp (fderiv ℝ G (E w))=(Q b).comp (fderiv ℝ G y-fderiv ℝ G (E w)):=by ext; simp
    rw [e];exact ((Q b).opNorm_comp_le _).trans ((mul_le_mul hb.2.le d (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _).symm)
#print axioms shrink
end ConditionalPowers.OriginalSmoothPatch
