import CutOverlaps.PairCurveBinary
import CutOverlaps.PairCurveGap
import CutOverlaps.PairCurveUnpad

/-! Realize the constant field with original labels. Only the
two padded words of each comparison need to be real on all real
points of the neighborhood. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Padding

variable {A : Type*} {U K : Set ℂ} {f : A → ℂ → ℂ} (t : Padding U f)
    {p q : ℕ → List A} {D : ℝ} {e : ℕ → ℝ}

theorem translations [Finite A] (fast : FastOn f p q K D e)
    (inv : MapsTo (f t.ref) K K) (zero : 0 ∈ interior K) (sub : K ⊆ U)
    {R : ℝ} (pos : 0 < R) (outer : U ⊆ closedBall 0 R) :
    ∃ (r : ℝ) (ℓ : ℕ), AnalyticOverlaps.Field.Realized f (t.pad ∘ p) (t.pad ∘ q)
      (discrepancies U f (t.pad ∘ p) (t.pad ∘ q)) U (closedBall 0 r) ℓ R := by
  obtain ⟨S,hs,room⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp zero)
  obtain ⟨r,σ,d,M,v,ℓ,hr,hrs,blocks,sep,lv⟩ := t.binary outer hs (room.trans sub)
  obtain ⟨δ,tiny,short⟩ := t.gap fast inv
  have large : closedBall (0:ℂ) (64*r) ⊆ U :=
    (closedBall_subset_closedBall hrs).trans (room.trans sub)
  have close : ∀ᶠ j : ℕ in atTop,
      Close U (word f (t.pad (p j))) (word f (t.pad (q j)))
        (t.κ^(t.pad (p j)).length) r (δ j) := by
    filter_upwards [short,tiny.eventually (gt_mem_nhds (show 0 < 4*r by positivity))]
      with j hj hδ
    exact ⟨t.branch _,t.branch _,t.op,large,hr,t.bound _,pow_pos t.pos _,hδ.le,
      fun z hz => hj _ (room (closedBall_subset_closedBall (by linarith : 32*r ≤ S) hz))⟩
  refine ⟨r,ℓ,?_⟩
  apply local_translations blocks sep lv t.op pos outer hr (isCompact_closedBall _ _)
    Subset.rfl (closedBall_subset_ball (by linarith)) ball_subset_closedBall
    t.base t.linear t.size.1 t.size.2
  · intro j
    rw [comp_apply,comp_apply,t.pad_length,t.pad_length,fast.length]
  · filter_upwards [close,fast.distinct,tiny.eventually (gt_mem_nhds zero_lt_one)] with j hj hn hδ
    exact hj.smallComparison hδ.le ball_subset_closedBall (t.distinct hr sub hn)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [close,tiny.eventually (gt_mem_nhds hε)] with j hj hδ z hz
  rw [dist_zero_left]
  exact (hj.bound (closedBall_subset_closedBall (by linarith : r ≤ 32*r) hz)).trans_lt hδ

end CutOverlaps.Curve.Padding