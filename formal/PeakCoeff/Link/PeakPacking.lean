import PeakCoeff.Link.PeakTransfer

/-! The no-two-peaks inequality is preserved at the limit by using
the same similarity for the two centers. This yields *uniform* relative
separation, with no new choice of a constant depending on the annulus. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology Metric Set
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

theorem center_sub (a : G) (u v : peakSpace T) :
    P.center a u-P.center a v = P.center a (u-v) := by
  unfold center
  rw [map_sub,Submodule.coe_sub]

theorem peaks_separated : ∃ B : ℝ, 0<B ∧ ∀ u, P.Peak u → ∀ v, P.Peak v →
    u ≠ v → ‖u‖ ≤ B*‖u-v‖ := by
  obtain ⟨B,η,hB,hη,h⟩ := T.relative_exclusion
  refine ⟨B,hB,fun u hu v hv hne => ?_⟩
  by_contra! hl
  have hx := P.universal_peak hu P.step_large
  have hy := P.universal_peak hv P.step_large
  obtain ⟨n,hn,hm⟩ := ((P.center_large P.step_large (sub_ne_zero.mpr hne) |>.eventually
    (eventually_ge_atTop 1)).and
    ((hx.2.add hy.2).eventually (lt_mem_nhds (sub_lt_self _ hη)))).exists
  have hd : B*‖P.center (P.step^n) u-P.center (P.step^n) v‖ ≤ ‖P.center (P.step^n) u‖ := by
    rw [P.center_sub,P.norm_center,P.norm_center,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left hl.le (inv_pos.mpr (P.S.pos _)).le
  rw [← P.center_sub] at hn
  exact (h _ _ hn hd).not_ge hm.le

theorem finite_annulus {a : ℝ} (ha : 0 < a) (b : ℝ) :
    {u | P.Peak u ∧ a ≤ ‖u‖ ∧ ‖u‖ ≤ b}.Finite := by
  obtain ⟨B,hB,h⟩ := P.peaks_separated
  let X := {u | P.Peak u ∧ a ≤ ‖u‖ ∧ ‖u‖ ≤ b}
  haveI := FiniteDimensional.proper ℝ (peakSpace T)
  obtain ⟨s,_,hs,hcover⟩ := (isCompact_closedBall (0 : peakSpace T) b).finite_cover_balls
    (show 0 < a/B/2 by positivity)
  have hc (i : X) : ∃ u : s, dist i.val u.val < a/B/2 := by
    have H := hcover (mem_closedBall_zero_iff.mpr i.property.2.2)
    obtain ⟨u,hu⟩ := mem_iUnion.mp H
    obtain ⟨hu',h'⟩ := mem_iUnion.mp hu
    exact ⟨⟨u,hu'⟩,h'⟩
  choose u hu using hc
  haveI := hs.to_subtype
  rw [← Set.finite_coe_iff]
  apply Finite.of_injective u
  intro i j he
  by_contra hne
  have hd : dist i.val j.val < a/B := by
    have hi := hu i
    rw [he] at hi
    have ht := dist_triangle_right i.val j.val (u j).val
    linarith only [ht,hi,hu j]
  have hd' : ‖i.val-j.val‖ < a/B := (dist_eq_norm i.val j.val).symm.trans_lt hd
  exact ((lt_div_iff₀' hB).mp hd').not_ge (i.property.2.1.trans
    (h _ i.property.1 _ j.property.1 (fun eq => hne (Subtype.ext eq))))

end PeakLink.Presentation
