import CutOverlaps.PacketGainGuardCopy

/-! A one-row variation estimate with an explicit dependence
on the number of letters. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {I U : Type} [Fintype I] [Fintype U]
    {q : U → ℝ} {w : U → I → ℝ} {r : ℝ}

theorem penalty_row (hw : ∀ u x, 0 ≤ w u x) (hq : ∀ u, 0 < q u) (u : U) :
    0 ≤ penalty (w u) (fun x => q u * marginal w x) :=
  penalty_nonneg (hw _) (fun x => mul_nonneg (hq u).le (marginal_nonneg hw x))
    fun x h => marginal_support hw u x ((mul_eq_zero.mp h).resolve_left (hq u).ne')

theorem fee_pos (hw : ∀ u x, 0 ≤ w u x) (hq : ∀ u, 0 < q u) :
    0 ≤ fee w q := sum_nonneg fun u _ => penalty_row hw hq u

theorem tv (hw : ∀ u x, 0 ≤ w u x) (h : ∑ x, marginal w x = 1)
    (hq : ∀ u, 0 < q u) (hr : 0 < r) (cap : r ≤ 1/2)
    (small : fee w q ≤ r^2) (u : U) :
    ∑ x, |w u x - q u * marginal w x| ≤ 3*r := by
  have bound : penalty (w u) (fun x => q u * marginal w x) ≤ r^2 :=
    (single_le_sum (s := univ) (fun i _ => penalty_row hw hq i) (mem_univ u)).trans small
  have mass : ∑ x, w u x ≤ 1 :=
    (sum_le_sum (s := univ) fun x _ => le_marginal hw u x).trans_eq h
  refine le_of_mul_le_mul_left ((variation_sum (hw u)
    (fun x => mul_nonneg (hq u).le (marginal_nonneg hw x))
    (fun x h => marginal_support hw u x ((mul_eq_zero.mp h).resolve_left (hq u).ne'))
    hr.le cap).trans ?_) hr
  linarith [mul_le_mul_of_nonneg_left mass (sq_nonneg r)]

def flat (_ : U) := (Fintype.card U:ℝ)⁻¹

lemma flat_pos [Nonempty U] (u : U) : 0 < flat u := by
  unfold flat
  positivity

variable [DecidableEq I] [DecidableEq U] [Nonempty U] {E : I → Prop} {c : ℝ}

theorem variation_copy (sym : I → U) (p : I → I) (hc : 0 ≤ c) (h : ∑ x, layer E c x = 1)
    (hr : 0 < r) (cap : r ≤ 1/2)
    (small : fee (joint (layer E c) sym p) flat ≤ r^2) (u v : U) :
    ∑ x, |aggregate (liftKey p) (layer (token E v) c) x -
      aggregate (liftKey p) (layer (slot E sym u) c) x| ≤ 3*(Fintype.card U:ℝ)*r := by
  have mass : ∑ x, marginal (joint (layer E c) sym p) x = 1 := by
    rw [joint_marginal, aggregate_total, h]
  have up := tv (joint_nonneg (layer_nonneg E hc) sym p) mass flat_pos hr cap small u
  rw [joint_marginal] at up
  apply le_trans _ ((mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (Fintype.card U))).trans_eq
    (by ring : (Fintype.card U:ℝ)*(3*r) = 3*(Fintype.card U:ℝ)*r))
  rw [mul_sum]
  refine sum_le_sum fun x _ => le_of_eq ?_
  have hn : (Fintype.card U:ℝ) ≠ 0 := by positivity
  rw [token_count E v p, slot_count, abs_sub_comm]
  conv_rhs =>
    lhs
    rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card U) : (0:ℝ) ≤ _)]
  rw [← abs_mul, mul_sub, flat, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end DistinctPressure.PacketGain.Guarding
