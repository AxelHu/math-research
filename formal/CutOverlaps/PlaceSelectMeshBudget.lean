import CutOverlaps.PlaceSelectMeshTerminal

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

open Cells DistinctPressure.PacketGain

private theorem lists_total {m : ℕ} {t : ℝ} (count : m ≤ depth t) :
    (m:ℝ) * (2 / (depth t:ℝ) * nine) ≤ 2 * nine := by
  have pos : (0:ℝ) < depth t := by unfold depth; positivity
  rw [← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mpr (by
    linarith only [(Nat.cast_le.mpr count : (m:ℝ) ≤ depth t)])) nine_nonneg

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {a b v w ρ : ℝ} {d : ℕ}

def gate (x : ℝ) := q.location p (depth x)

def track (x : ℝ) := q.info p (depth x)

theorem total_error (inv : q.Inverse φ I d) (av : 2 ≤ a) (vv : 2 ≤ v)
    (ma : m ≤ depth a) (mv : m ≤ depth v)
    (back : (2:ℝ)^(d*m+1) * period (depth w) ≤ radius (depth a))
    (fwd : (2:ℝ) * period (depth b) ≤ radius (depth v)) :
    (∑ j ∈ Finset.range m,
      (q.forwardError (q.gate p v) (q.gate p b) j + q.inverseError (q.gate p w) (q.gate p a) j)) ≤
      4 * nine := by
  have forward (j : ℕ) :
      q.forwardError (q.gate p v) (q.gate p b) j ≤ 2 / (depth v:ℝ) * nine := by
    refine q.bill p _ vv ?_
    intro x y h
    exact (q.forward_prefix p (j := j) h.1).trans
      ((q.size p (w := shift j x) (u := shift j y) (v := depth b) h.2).trans fwd)
  have reverse (j : ℕ) (le : j ≤ m) :
      q.inverseError (q.gate p w) (q.gate p a) j ≤ 2 / (depth a:ℝ) * nine := by
    refine q.moved_bill p _ j av ?_
    intro x y h
    have fee : (2:ℝ)^(d*j) ≤ 2^(d*m) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ le)
    rw [pow_succ,mul_assoc] at back
    exact (q.reverse_prefix p inv (j := j) h.1).trans ((mul_le_mul fee
      (q.size p (v := depth w) h.2) dist_nonneg (by positivity)).trans back)
  refine le_trans (Finset.sum_le_sum (s := Finset.range m) fun j hj =>
    add_le_add (forward j) (reverse j (Finset.mem_range.mp hj).le)) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add]
  exact (add_le_add (lists_total mv) (lists_total ma)).trans_eq (by ring)

theorem shifted_test {P : Cells (Path q.R)} (known : (CutOverlaps.words q.R k).refines P)
    (uniform : q.Uniform φ I P k ρ) (inv : q.Inverse φ I d)
    (av : 2 ≤ a) (vv : 2 ≤ v) (order : w ≤ v)
    (ma : k+l ≤ depth a) (mv : k+l ≤ depth v)
    (back : (2:ℝ)^(d*(k+l)+1) * period (depth w) ≤ radius (depth a))
    (fwd : (2:ℝ) * period (depth b) ≤ radius (depth v))
    (small : ρ ≤ period (depth w+1)) :
    cmi q.paths (CutOverlaps.words q.R k) ((q.later k l).pair (q.gate p v)) P ≤
      (k+l:ℕ) * (q.track p b - q.track p a) + 5 * nine := by
  have step := q.row_test (l := l) known (q.nested p (depth_mono order))
    (q.ahead p (depth w+2)) (q.ahead p (depth a)) (q.ahead p (depth b))
  have bill := q.total_error p inv av vv ma mv back fwd
  have last := q.terminal p uniform l (depth w) small
  refine step.trans ((add_le_add (add_le_add le_rfl bill) last).trans_eq ?_)
  change _ + 4 * nine + nine = _ + 5 * nine
  simp only [track,info,singleInfo]
  ring

end Pack

end CutOverlaps.History.Sets
