import CutOverlaps.GrowthDisc

/-! Uniform global estimate on a compact connected set. For each
function the same finite set of exceptional centers works for every
small radius. Only the binary growth rank enters the cardinality. -/

noncomputable section
open Set Metric
open scoped Classical
namespace CutOverlaps.Zeros

variable {J I : Set ℂ} {r : ℝ} {n : ℕ}

structure Layout (I J : Set ℂ) (r : ℝ) (a : ℕ) (Y : Finset I) : Prop where
  radius : 0 < r
  small : 8*r ≤ 1
  room : ∀ y ∈ I, closedBall y (33*r) ⊆ J
  cost : 0 < a
  transfer : ∀ x ∈ I, ∀ y ∈ I, Chain J r x y a
  cover : I ⊆ ⋃ y ∈ Y, ball (y:ℂ) r

theorem layout (compact : IsCompact I) (conn : IsPreconnected I) (live : I.Nonempty)
    (inside : I ⊆ interior J) :
    ∃ r : ℝ, ∃ a : ℕ, ∃ Y : Finset I, Layout I J r a Y := by
  obtain ⟨s,pos,cap,room⟩ := Amplitude.uniform_ball compact inside
  let r := s/33
  have p : 0 < r := by unfold r; positivity
  have small : 8*r ≤ 1 := by unfold r; linarith only [cap]
  have space (w) (hw : w ∈ I) : closedBall w (33*r) ⊆ J := by
    rw [show 33*r = s by unfold r; ring]
    exact room _ hw
  have near (w) (hw : w ∈ I) : closedBall w (5*r) ⊆ J := by
    intro z hz
    exact space _ hw (mem_closedBall.mpr
      ((mem_closedBall.mp hz).trans (by linarith only [p])))
  obtain ⟨x,hx⟩ := live
  obtain ⟨a,size,all⟩ := uniform_chain compact conn hx p near
  obtain ⟨Y,cover⟩ := compact.elim_nhds_subcover' (fun y _ => ball y r)
    (fun y _ => ball_mem_nhds _ p)
  exact ⟨r,a*a,Y,p,small,space,Nat.mul_pos size size,
    fun u hu v hv => (all u hu).symm.trans (all v hv),cover⟩

theorem Layout.discs {a : ℕ} {Y : Finset I} (t : Layout I J r a Y)
    {f : ℂ → ℂ} {M : ℝ} (bounded : Bounded J f M) (positive : 0 < n)
    {x : ℂ} (hx : x ∈ I) (anchor : M ≤ (2:ℝ)^n * ‖f x‖) :
    ∃ S : Finset ℂ, S.card ≤ Y.card * (a*n) ∧
      ∀ z ∈ I, PointBounds f M r (a*n) S z := by
  have begin_peak : Peak f M r x n :=
    ⟨x,mem_closedBall_self t.radius.le,anchor⟩
  have at_center (y : I) : Peak f M r y (a*n) :=
    (t.transfer x hx _ y.property).forward _ _ bounded n positive begin_peak
  choose exceptional size estimates using fun y : I =>
    disc_at_peak t.radius t.small (t.room _ y.property) bounded
      (Nat.mul_pos t.cost positive) (at_center y)
  refine ⟨Y.biUnion exceptional,?_ ,?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    have h := Finset.sum_le_sum fun y (_ : y ∈ Y) => size y
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
  intro z hz τ hτ away
  obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (t.cover hz)
  exact estimates y z near τ hτ (fun w hw =>
    away w (Finset.mem_biUnion.mpr ⟨y,hy,hw⟩))

end CutOverlaps.Zeros
