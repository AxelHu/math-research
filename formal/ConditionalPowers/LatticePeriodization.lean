import ConditionalPowers.TorusSeries
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Topology.Algebra.Module.Basic

/-! A genuine periodization of a compactly supported continuous
parameter cutoff. Only finitely many lattice translates contribute
near each parameter point. -/
noncomputable section
namespace ConditionalPowers.LatticePeriodization
open Filter Set Metric
open scoped Topology
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (L : Submodule ℤ W) [DiscreteTopology L]

def periodize (f : W→ℂ) (x : W) : ℂ :=
  ∑' z : L, f (x+(z:W))

theorem periodize_continuous (f : W→ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (periodize L f) := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0:W)
  have hL : IsClosed (X:=W) L := @AddSubgroup.isClosed_of_discrete _ _ _ _ _
    L.toAddSubgroup (inferInstanceAs (DiscreteTopology L))
  apply continuous_iff_continuousAt.mpr
  intro x
  let K := closedBall (0:W) (‖x‖+1+R)
  have hF : ((fun z : L => (z:W)) ⁻¹' (K ∩ (L:Set W))).Finite :=
    (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x:=(0:W))) hL).preimage_embedding (.subtype _)
  let T := hF.toFinset
  have hEq : periodize L f =ᶠ[𝓝 x] (fun y => ∑ z∈T, f (y+(z:W))) := by
    filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
    apply tsum_eq_sum
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hz'
    apply hz
    rw [Set.Finite.mem_toFinset]
    have hR' : ‖y+(z:W)‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hR hz'
    have hy' : ‖y‖≤‖x‖+1 := by
      have h := dist_triangle y x 0
      simp only [dist_zero_right] at h
      have hxy := mem_ball.mp hy
      linarith
    have hz'': ‖(z:W)‖ ≤ ‖x‖+1+R := by
      calc
        _ = ‖(y+(z:W))-y‖ := by rw [add_comm,add_sub_cancel_right]
        _ ≤ ‖y+(z:W)‖+‖y‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    exact ⟨by simpa only [K,mem_closedBall,dist_zero_right] using hz'',z.2⟩
  exact (continuous_finset_sum _ (fun z _ => hf.comp (continuous_id.add continuous_const))).continuousAt.congr
    hEq.symm

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DiscreteTopology L] in
theorem periodize_periodic (f : W→ℂ) (l : L) :
    Function.Periodic (periodize L f) (l:W) := by
  intro x
  unfold periodize
  calc
    _ = ∑' z : L, f (x+((Equiv.addLeft l z : L):W)) := by
      apply tsum_congr
      intro z
      change f (x+(l:W)+(z:W)) = f (x+((l+z:L):W))
      rw [Submodule.coe_add,add_assoc]
    _ = _ := (Equiv.addLeft l).tsum_eq (fun z : L => f (x+(z:W)))

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DiscreteTopology L] in
theorem periodize_agrees (f : W→ℂ) (x : W)
    (h : ∀ z : L,z≠0 → f (x+(z:W))=0) : periodize L f x=f x := by
  classical
  rw [periodize,tsum_eq_sum (s:={0}) (fun z hz => h z (by simpa using hz)),Finset.sum_singleton]
  simp

/-- The actual periodization descends to a continuous function on
the compact-quotient parameter space, not merely a choice of values
on representatives. -/
def periodizedContinuous (f : W→ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    C(W ⧸ L,ℂ) := by
  have E (a b : W) (hab : Submodule.quotientRel L a b) :
      periodize L f a = periodize L f b := by
    have hm : -a+b∈L := QuotientAddGroup.leftRel_apply.mp hab
    let z : L := ⟨-a+b,hm⟩
    have H := periodize_periodic L f z a
    rw [show a+(z:W)=b from by change a+(-a+b)=b; abel] at H
    exact H.symm
  exact ⟨Quotient.lift (periodize L f) E,
    continuous_quot_lift E (periodize_continuous L f hf hs)⟩

@[simp] theorem periodizedContinuous_apply (f : W→ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (x : W) :
    periodizedContinuous L f hf hs (Submodule.Quotient.mk x) = periodize L f x := rfl

end ConditionalPowers.LatticePeriodization
