import ConditionalPowers.OriginalReturnClopen
import ConditionalPowers.OriginalReturnDirections
import ConditionalPowers.OriginalReturnNearest

/-! Every compact group of real linear isometries in finite dimension
has finitely many components. We use only compactness, the clopen
description of the identity component and elementary estimates for powers. -/

noncomputable section
open Set Topology Filter
namespace ConditionalPowers.OriginalRotationTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
variable (K : Subgroup (Rot V)) [CompactSpace K]

theorem identity_open :
    IsOpen ((Subgroup.connectedComponentOfOne K : Subgroup K) : Set K) := by
  let H := Subgroup.connectedComponentOfOne K
  by_contra failure
  obtain ⟨x,hx,hm,lim⟩ := representatives H isClosed_connectedComponent failure
  have hdir (j : ℕ) : direction (x j) ∈ Metric.closedBall (0 : Op V) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,direction_norm (hx j)]
  obtain ⟨u,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0 : Op V) 1).tendsto_subseq hdir
  let y := x ∘ φ
  have limy : Tendsto y atTop (𝓝 1) := lim.comp hφ.tendsto_atTop
  have hstep : Tendsto (fun n => ‖step (y n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,step_one,norm_zero] using
      (step_cont.norm.continuousAt.tendsto.comp limy)
  have cone : ∀ᶠ n in atTop, dist (direction (y n)) u < 1/8 :=
    (Metric.tendsto_nhds.mp hlim) _ (by norm_num)
  obtain ⟨j,hs,hj⟩ := ((hstep.eventually (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))).and
    cone).exists
  have hj' : y j ≠ 1 := hx _
  have hp := norm_pos_iff.mpr (step_ne_zero hj')
  let T := {g : K | ‖step g - step (y j)‖ ≤ 3/4 * ‖step (y j)‖}
  have closed : IsClosed T :=
    isClosed_le (step_cont.sub continuous_const).norm continuous_const
  have hits : ∀ᶠ i in atTop, ∃ m : ℕ, (y i)^m ∈ T := by
    filter_upwards [cone,hstep.eventually (gt_mem_nhds
      (show 0 < ‖step (y j)‖/4 by positivity))] with i hi hr
    have h : dist (direction (y i)) (direction (y j)) < 1/4 := by
      linarith [dist_triangle_right (direction (y i)) (direction (y j)) u]
    exact direction_close hj' (hx (φ i)) hs.le hr h
  obtain ⟨z,hz,hz'⟩ := power_hit closed limy hits
  have he : ‖step (y j)‖ ≤ ‖step (y j) - step z‖ := hm (φ j) z hz'
  rw [norm_sub_rev] at he
  change ‖step z - step (y j)‖ ≤ 3/4 * ‖step (y j)‖ at hz
  linarith

theorem finite_components : (Subgroup.connectedComponentOfOne K).FiniteIndex :=
  Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Subgroup.quotient_finite_of_isOpen _ (identity_open K))

end ConditionalPowers.OriginalRotationTopology
