import CutOverlaps.PacketGainRowCoarse

/-! Uniform total error for an arbitrarily long row. At most two
lists of three are paid in total across all forward and inverse
comparisons. One further list pays the terminal replacement. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

private theorem lists_total {m : ℕ} {t : ℝ} (count : m ≤ depth t) :
    (m:ℝ) * (1 / (depth t:ℝ) * three) ≤ three := by
  have pos : (0:ℝ) < depth t := by unfold depth; positivity
  rw [← mul_assoc,one_div,← div_eq_mul_inv]
  exact mul_le_of_le_one_left three_nonneg ((div_le_one pos).mpr (Nat.cast_le.mpr count))

namespace Source
variable {r m k l : ℕ} {a b v w ρ : ℝ}

theorem total_error (inv : q.Inverse r) (av : 2 ≤ a) (vv : 2 ≤ v)
    (ma : m ≤ depth a) (mv : m ≤ depth v)
    (back : (2:ℝ)^(r*m) * period (depth w) ≤ radius (depth a))
    (fwd : period (depth b) ≤ radius (depth v)) :
    (∑ i ∈ Finset.range m,
      (q.forwardError (q.gate v) (q.gate b) i + q.inverseError (q.gate w) (q.gate a) i)) ≤
      2 * three := by
  have forward (i : ℕ) :
      q.forwardError (q.gate v) (q.gate b) i ≤ 1 / (depth v:ℝ) * three := by
    refine q.gate_bill _ vv ?_
    intro x y h
    exact (q.forward_prefix h.1).trans
      ((q.gate_size b (shift i x) (shift i y) h.2).trans fwd)
  have reverse (i : ℕ) (le : i ≤ m) :
      q.inverseError (q.gate w) (q.gate a) i ≤ 1 / (depth a:ℝ) * three := by
    refine q.moved_bill _ i av ?_
    intro x y h
    have p : (2:ℝ)^(r*i) ≤ 2^(r*m) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ le)
    exact (q.reverse_prefix inv h.1).trans ((mul_le_mul p
      (q.gate_size w x y h.2) (abs_nonneg _) (by positivity)).trans back)
  refine le_trans (Finset.sum_le_sum (s := Finset.range m) fun i hi =>
    add_le_add (forward i) (reverse i (Finset.mem_range.mp hi).le)) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add,two_mul]
  exact add_le_add (lists_total mv) (lists_total ma)

theorem shifted_test {F : Cells (Path q.A)} (known : (words q.A k).refines F)
    (uniform : q.Uniform F k ρ) (inv : q.Inverse r)
    (av : 2 ≤ a) (vv : 2 ≤ v) (order : w ≤ v)
    (ma : k+l ≤ depth a) (mv : k+l ≤ depth v)
    (back : (2:ℝ)^(r*(k+l)) * period (depth w) ≤ radius (depth a))
    (fwd : period (depth b) ≤ radius (depth v))
    (small : ρ ≤ period (depth w+1)) :
    cmi q.paths (words q.A k) ((q.later k l).pair (q.gate v)) F ≤
      (k+l:ℕ) * (q.track b - q.track a) + 3 * three := by
  have step := q.row_test (l := l) known (q.nested_gate order)
    (ahead_location q.model (depth w+1)) (q.gate_future a) (q.gate_future b)
  have bill := q.total_error inv av vv ma mv back fwd
  have last := q.terminal uniform l w small
  refine step.trans ((add_le_add (add_le_add le_rfl bill) last).trans_eq ?_)
  change _ + 2 * three + three = _ + 3 * three
  simp only [track,singleInfo]
  ring

theorem to_ordinary (F J D : Cells (Path q.A)) (v : ℝ) :
    cmi q.paths D (J.pair (q.atScale v)) F ≤
      cmi q.paths D (J.pair (q.gate v)) F + three := by
  rw [cmi_chain,cmi_chain,add_assoc]
  refine add_le_add le_rfl ((exchange q.paths D (F.pair J) (q.atScale v) (q.gate v)).trans ?_)
  exact add_le_add le_rfl ((entropy_mono _ MeasurableSet.univ _ (snd _ _)).trans
    (q.transfer_ordinary v))

end Source
end DistinctPressure.PacketGain
