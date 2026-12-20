import MobiusOverlaps.Dimension

/-! The compact set used to take the derivative supremum is the
unique nonempty compact invariant subset of the closed unit ball. -/

noncomputable section
open Set Metric Filter Topology
namespace MobiusOverlaps.Example

theorem compactSet_invariant :
    compactSet = ⋃ a : Letter, transform [a] '' compactSet := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,y,hy,rfl⟩ := backward hx
    refine mem_iUnion.mpr ⟨a,_,mem_image_of_mem chart hy,?_⟩
    rw [transform,chart.symm_apply_apply]
    rfl
  · intro h
    obtain ⟨a,_,⟨x,hx,rfl⟩,rfl⟩ := mem_iUnion.mp h
    rw [transform,chart.symm_apply_apply]
    exact mem_image_of_mem chart (forward a hx)

theorem compactSet_unique {K : Set Space} (ne : K.Nonempty) (hk : IsCompact K)
    (hu : K ⊆ closedBall (0:Space) 1) (hi : K = ⋃ a : Letter, transform [a] '' K) :
    K = compactSet := by
  have sub (n : ℕ) (z : Space) (hz : z ∈ K) : chart.symm z ∈ layer n := by
    induction n generalizing z with
    | zero => exact read_ball.mpr (hu hz)
    | succ n ih =>
      rw [hi] at hz
      obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hz
      rw [layer,transform,chart.symm_apply_apply]
      exact mem_iUnion.mpr ⟨a,_,ih y hy,rfl⟩
  have fw (w : List Letter) {z : Space} (hz : z ∈ K) : transform w z ∈ K := by
    induction w with
    | nil => simpa [transform,run,compose] using hz
    | cons a w ih =>
      rw [hi]
      refine mem_iUnion.mpr ⟨a,_,ih,?_⟩
      rw [transform,transform,chart.symm_apply_apply]
      rfl
  apply Subset.antisymm
  · exact fun z hz => ⟨_,mem_iInter.mpr (fun n => sub n z hz),chart.apply_symm_apply z⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := ne
  rw [←hk.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (radius_limit.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw,y,hy,rfl⟩ := prefix_exists n hx
  refine ⟨_,fw w hz,?_⟩
  have a := chart_ball.mpr (in_unit hy)
  have bound := contraction w a (hu hz)
  rw [transform,chart.symm_apply_apply,hw] at bound
  refine bound.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn)
  have e := dist_triangle (chart y) 0 z
  rw [dist_comm (0 : Space) z] at e
  linarith [mem_closedBall.mp a,mem_closedBall.mp (hu hz)]

end MobiusOverlaps.Example
