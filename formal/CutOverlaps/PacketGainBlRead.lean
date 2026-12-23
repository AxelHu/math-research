import CutOverlaps.PacketGainBlPieces
import CutOverlaps.PacketGainBlDyadic
import CutOverlaps.PacketGainListCoordinates

/-! Local control on an interval gives log-Lipschitz constant
one after composition with the short product. -/

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {r ε : ℝ} {k : ℕ}

open History.Tail Probe Angles Extend

theorem product_gap (u v H : Piece G) (x : unitInterval) :
    discrepancy (u.join H).wordFun (v.join H).wordFun x = gap u v (H.act x) := by
  rw [discrepancy,Piece.word_eq,Piece.word_eq,Piece.join_act,Piece.join_act]
  rfl

structure Short (H : Piece G) (k : ℕ) (ε : ℝ) : Prop where
  span : tolerance H.cost ≤ ε
  speed : 12*(k:ℝ)*tolerance H.cost ≤ ε

theorem Window.read {u v H : Piece G}
    (h : Window (gap u v) (H.act 0) r 4 ε k) (pos : 0 < ε) (small : ε ≤ r)
    (short : Short H k ε) :
    Localized (u.join H).wordFun (v.join H).wordFun 1 := by
  have near (x : unitInterval) := (span H 0 x).trans short.span
  have le (x y : unitInterval) :
      radial (gap u v (H.act x)) - radial (gap u v (H.act y)) ≤ dist x y := by
    apply h.radial_le pos small (near x) (near y)
    refine (mul_le_mul_of_nonneg_left (History.Tail.forward H x y) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right short.speed dist_nonneg
  refine ⟨?_,?_⟩
  · intro x hx
    exact (product_gap u v H ⟨x,hx⟩).symm ▸ h.live _ (near ⟨x,hx⟩)
  intro x hx y hy
  rw [one_mul,abs_sub_le_iff,show discrepancy _ _ x = _ from product_gap u v H ⟨x,hx⟩,
    show discrepancy _ _ y = _ from product_gap u v H ⟨y,hy⟩]
  exact ⟨le ⟨x,hx⟩ ⟨y,hy⟩,(le ⟨y,hy⟩ ⟨x,hx⟩).trans_eq (dist_comm _ _)⟩

end DistinctPressure.PacketGain.Localization
