import CutOverlaps.LocalSecant

/-! A derivative bound by the modulus gives uniform relative
oscillation on a small ball. No logarithm branch is used. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Amplitude

variable {𝕜 : Type*} [RCLike 𝕜] {I J : Set 𝕜} {x y : 𝕜} {d : ℝ} {F : 𝕜 → 𝕜}

structure Controlled (J : Set 𝕜) (F : 𝕜 → 𝕜) : Prop where
  smooth : ∀ z ∈ J, DifferentiableAt 𝕜 F z
  bound : ∀ z ∈ J, ‖deriv F z‖ ≤ ‖F z‖

theorem Controlled.ball (h : Controlled J F) (compact : IsCompact J)
    (pos : 0 < d) (small : d ≤ 1/4) (inside : closedBall x d ⊆ J)
    (near : dist y x ≤ d) : ‖F y - F x‖ ≤ 2 * dist y x * ‖F x‖ := by
  have center : x ∈ closedBall x d := mem_closedBall_self pos.le
  have cl := compact.of_isClosed_subset isClosed_closedBall inside
  have cont : ContinuousOn (fun z => ‖F z‖) (closedBall x d) :=
    fun z hz => (h.smooth _ (inside hz)).continuousAt.norm.continuousWithinAt
  obtain ⟨w,hw,maximal⟩ := cl.exists_isMaxOn ⟨x,center⟩ cont
  have diff (z) (hz : z ∈ closedBall x d) : DifferentiableAt 𝕜 F z := h.smooth _ (inside hz)
  have bound (z) (hz : z ∈ closedBall x d) : ‖deriv F z‖ ≤ ‖F w‖ :=
    (h.bound _ (inside hz)).trans (maximal hz)
  have localBound (z) (hz : z ∈ closedBall x d) : ‖F z - F x‖ ≤ ‖F w‖ * dist z x := by
    rw [dist_eq_norm]
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le diff bound center hz
  have sup : ‖F w‖ ≤ 2 * ‖F x‖ := by
    have step := (localBound _ hw).trans (mul_le_mul_of_nonneg_left
      ((mem_closedBall.mp hw).trans small) (norm_nonneg _))
    linarith only [norm_le_norm_sub_add (F w) (F x),step,norm_nonneg (F w)]
  exact (localBound _ (mem_closedBall.mpr near)).trans
    ((mul_le_mul_of_nonneg_right sup dist_nonneg).trans_eq (by ring))

theorem Controlled.adjacent (h : Controlled J F) (compact : IsCompact J)
    (pos : 0 < d) (small : d ≤ 1/4) (inside : closedBall x d ⊆ J)
    (near : dist y x ≤ d) : ‖F y‖ ≤ 2 * ‖F x‖ ∧ ‖F x‖ ≤ 2 * ‖F y‖ := by
  have b := h.ball compact pos small inside near
  have e := mul_le_mul_of_nonneg_right (near.trans small) (norm_nonneg (F x))
  have a := norm_le_norm_sub_add (F x) (F y)
  rw [norm_sub_rev] at a
  constructor
  · linarith only [b,e,norm_nonneg (F x),norm_le_norm_sub_add (F y) (F x)]
  linarith only [a,b,e]

theorem uniform_ball (compact : IsCompact I) (inside : I ⊆ interior J) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∀ x ∈ I, closedBall x d ⊆ J := by
  obtain ⟨r,pos,near⟩ := compact.exists_cthickening_subset_open isOpen_interior inside
  refine ⟨min r (1/4),lt_min pos (by norm_num),min_le_right _ _,?_⟩
  intro x hx y hy
  exact interior_subset (near (mem_cthickening_of_dist_le _ _ r I hx
    ((mem_closedBall.mp hy).trans (min_le_left _ _))))

end CutOverlaps.Amplitude
