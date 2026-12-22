import CutOverlaps.PairChartWords
import CutOverlaps.CircleExterior

/-! Propagate a graph bound in the image of the inner compactum
and choose a compact enlargement back in the contracting coordinate. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Growth.Charted
open Components Barrier AnalyticOverlaps.Field

variable {A : Type*} [Nonempty A] {g : A → ℂ → ℂ}
    {I J Ω U : Set ℂ} {H : ℂ → ℂ} (r : RegularSystem g I J)
    (h : Coordinate Ω H) (sub : J ⊆ Ω)

include r h sub in
theorem exterior (compact : IsCompact I) (conn : IsPreconnected I) (live : I.Nonempty)
    (op : IsOpen U) (inside : H '' I ⊆ U) :
    ∃ V a, RegularSystem g I V ∧ V ⊆ J ∧ Spread (H '' I) (H '' V) U a := by
  obtain ⟨c,R,_,pr,start,_⟩ := disk r h sub live
  have cont := h.image_continuous (r.sub.trans sub)
  have compact' := compact.image_of_continuousOn cont
  obtain ⟨δ,pδ,wide⟩ := compact'.exists_cthickening_subset_open op inside
  let t := min R (δ/4)
  have pos : 0 < t := lt_min pr (by positivity)
  have small : 4*t ≤ δ := by linarith only [show t ≤ δ/4 from min_le_right _ _]
  have room (x : ℂ) (hx : x ∈ H '' I) : ball x (4*t) ⊆ U :=
    (ball_subset_ball small).trans
      (ball_subset_closedBall.trans ((closedBall_subset_cthickening hx δ).trans wide))
  obtain ⟨a,all⟩ := uniform compact' (conn.image H cont) (start (mem_ball_self pr)) pos room
  let W := interior J ∩ interior (H ⁻¹' thickening t (H '' I))
  have keep : I ⊆ W := by
    intro x hx
    refine ⟨r.inside hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (h.analytic x (sub (r.sub hx))).continuousAt
      (isOpen_thickening.mem_nhds (self_subset_thickening pos _ (mem_image_of_mem H hx)))
  obtain ⟨d,pd,valid⟩ := compact.exists_cthickening_subset_open
    (isOpen_interior.inter isOpen_interior) keep
  let V := cthickening d I
  have inner : I ⊆ interior V :=
    (self_subset_thickening pd I).trans (thickening_subset_interior_cthickening _ _)
  have outer : V ⊆ J := fun _ hx => interior_subset (valid hx).1
  refine ⟨V,a,Growth.restrict r compact.cthickening inner outer,outer,?_⟩
  rintro n f eq diff M pm control _ ⟨z,hz,rfl⟩
  have near : H z ∈ thickening t (H '' I) :=
    show z ∈ H ⁻¹' thickening t (H '' I) from interior_subset (valid hz).2
  obtain ⟨x,hx,close⟩ := mem_thickening_iff.mp near
  exact all x hx n f eq diff M pm
    (fun _ hit => control _ (start (ball_subset_ball (min_le_left _ _) hit))) _
    (mem_ball.mpr close)

end CutOverlaps.Growth.Charted
