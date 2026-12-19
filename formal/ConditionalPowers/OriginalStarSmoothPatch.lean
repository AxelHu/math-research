import ConditionalPowers.OriginalSmoothPatch
import Mathlib.Tactic
noncomputable section
open Set Metric Filter Function Topology
namespace ConditionalPowers.OriginalStarSmoothPatch
open TransferStops FirstGoodCylinders
variable {I:Type*} {B:I→Type*} [∀ i,TopologicalSpace (B i)]
    {A X E V:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Pin and centre Taylor bounds share a genuine open smooth patch. Choose the two bounds before the physical Fourier neighborhood; shrinking the central prefix and the pin rectangle later does not change them. -/
theorem shrink (a:A) (code:Addr B→X) (cc:Continuous code) (z:Addr B) (U:Set (A×X)) (op:IsOpen U) (mem:(a,code z)∈U)
    (e:X→L[ℝ]E) (f:A×X→V) (P:A×X→E→L[ℝ]V) (D:A×X→A→L[ℝ](E→L[ℝ]V))
    (cp:ContDiffOn ℝ 1 P U) (cd:ContDiffOn ℝ 1 D U)
    (df:∀ b y,(b,y)∈U → HasFDerivAt (fun t=>f (b,t)) ((P (b,y)).comp e) y)
    (dp:∀ b y,(b,y)∈U → HasFDerivAt (fun t=>P (t,y)) (D (b,y)) b):
    ∃ Kp Kc:ℝ,0≤Kp ∧ 0≤Kc ∧ ∀ δ:ℝ,0<δ → ∃ (v:Rect B) (A':Set A) (r:ℝ),
      IsOpen A' ∧ a∈A' ∧ A'⊆closedBall a δ ∧ z∈rectangle v ∧ rectangle v⊆code ⁻¹' closedBall (code z) δ ∧ 0<r ∧
      (∀ b∈A',∀ w∈rectangle v,∀ y∈ball (code w) r,HasFDerivAt (fun t=>f (b,t)) ((P (b,y)).comp e) y) ∧
      (∀ b∈A',∀ w∈rectangle v,∀ y∈ball (code w) r,‖(P (b,y)).comp e-(P (b,code w)).comp e‖≤Kc*‖y-code w‖) ∧
      (∀ w∈rectangle v,∀ b∈A',∀ y∈ball b r,HasFDerivAt (fun t=>P (t,code w)) (D (y,code w)) y) ∧
      (∀ w∈rectangle v,∀ b∈A',∀ y∈ball b r,‖D (y,code w)-D (b,code w)‖≤Kp*‖y-b‖):=by
  obtain ⟨L,W,hW,lp⟩:=((cp _ mem).contDiffAt (op.mem_nhds mem)).exists_lipschitzOnWith
  obtain ⟨H,T,hT,ld⟩:=((cd _ mem).contDiffAt (op.mem_nhds mem)).exists_lipschitzOnWith
  obtain ⟨s,hs,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem (inter_mem hW hT) (op.mem_nhds mem))
  refine ⟨H,(L:ℝ)*‖e‖,H.coe_nonneg,by positivity,?_⟩
  intro δ pos
  let r:=min (s/3) δ
  have hr:0<r:=lt_min (by positivity) pos
  have rs:r≤s/3:=min_le_left _ _
  have rd:r≤δ:=min_le_right _ _
  let A':=ball a r
  obtain ⟨n,hn,inc⟩:=OriginalOpenRectangles.shrink z (code ⁻¹' ball (code z) r) (isOpen_ball.preimage cc) (mem_ball_self hr)
  let v:=OriginalOpenRectangles.atDepth z n
  have left (b:A) (hb:b∈A') (y:A) (hy:y∈ball b r):dist y a<s:=by
    have h1:=mem_ball.mp hy;have h2:=mem_ball.mp hb;have h3:=dist_triangle y b a;linarith
  have right (w:Addr B) (hw:w∈rectangle v) (y:X) (hy:y∈ball (code w) r):dist y (code z)<s:=by
    have h1:=mem_ball.mp hy;have h2:=mem_ball.mp (inc hw);have h3:=dist_triangle y (code w) (code z);linarith
  have inside (b:A) (y:X) (ba:dist b a<s) (yz:dist y (code z)<s):(b,y)∈(W∩T)∩U:=by
    apply sub;rw [←ball_prod_same];exact ⟨ba,yz⟩
  refine ⟨v,A',r,isOpen_ball,mem_ball_self hr,(fun _ hb=>closedBall_subset_closedBall rd (ball_subset_closedBall hb)),hn,
    (fun _ hw=>closedBall_subset_closedBall rd (ball_subset_closedBall (inc hw))),hr,?_,?_,?_,?_⟩
  · intro b hb w hw y hy;exact df _ _ (inside b y (left b hb b (mem_ball_self hr)) (right w hw y hy)).2
  · intro b hb w hw y hy
    have bclose:=left b hb b (mem_ball_self hr)
    have near:=lp.dist_le_mul (b,y) (inside _ _ bclose (right w hw y hy)).1.1 (b,code w) (inside _ _ bclose (right w hw _ (mem_ball_self hr))).1.1
    rw [Prod.dist_eq,max_eq_right (by simp),dist_eq_norm,dist_eq_norm] at near
    have eq:(P (b,y)).comp e-(P (b,code w)).comp e=(P (b,y)-P (b,code w)).comp e:=by ext t;rfl
    rw [eq];exact ((P (b,y)-P (b,code w)).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right near (norm_nonneg _)).trans_eq (by ring))
  · intro w hw b hb y hy;exact dp _ _ (inside y _ (left b hb y hy) (right w hw _ (mem_ball_self hr))).2
  · intro w hw b hb y hy
    have yc:=right w hw _ (mem_ball_self hr)
    have near:=ld.dist_le_mul (y,code w) (inside _ _ (left b hb y hy) yc).1.2 (b,code w) (inside _ _ (left b hb b (mem_ball_self hr)) yc).1.2
    rw [Prod.dist_eq,max_eq_left (by simp),dist_eq_norm,dist_eq_norm] at near
    exact near
#print axioms shrink
end ConditionalPowers.OriginalStarSmoothPatch
