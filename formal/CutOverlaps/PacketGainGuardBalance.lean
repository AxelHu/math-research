import CutOverlaps.PacketGainGuardPairs
import CutOverlaps.PacketGainGuardTV

/-! If both relative entropies are small, the actual supported
arrows transport most of the uniform mass for every letter. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    {E : I → Prop} {p q : I → I} {v : U} {sym : I → U}

variable [Nonempty U] (m : Pairs E sym p q v) {c r : ℝ}

theorem Pairs.balance (hc : 0 ≤ c) (h : ∑ x, layer E c x = 1)
    (hr : 0 < r) (cap : r ≤ 1/2)
    (small : fee (joint (layer E c) sym p) flat + fee (joint (layer E c) sym q) flat ≤ r^2)
    (u : U) :
    loss (m.arrows u) (layer (token E v) c) (layer (token E v) c) ≤
      6*(Fintype.card U:ℝ)*r := by
  have h₁ := fee_pos (joint_nonneg (layer_nonneg E hc) sym p) flat_pos
  have h₂ := fee_pos (joint_nonneg (layer_nonneg E hc) sym q) flat_pos
  have a := ((m.right u).lost c).trans
    (variation_copy sym q hc h hr cap (by linarith) u v)
  have b := (m.left u).flip.lost c
  simp_rw [abs_sub_comm (aggregate (liftKey p) (layer (slot E sym u) c) _)] at b
  have b' := b.trans (variation_copy sym p hc h hr cap (by linarith) u v)
  exact (loss_trans _ _ (layer_nonneg (slot E sym u) hc)).trans
    ((add_le_add a b').trans_eq (by ring))

omit [DecidableEq U] [Nonempty U] in
theorem token_total (v : U) (p : I → I) (h : ∑ x, layer E c x = 1) :
    ∑ y, layer (token E v) c y = 1 := by
  rw [← aggregate_total (liftKey p), token_count, aggregate_total, h]

end DistinctPressure.PacketGain.Guarding
