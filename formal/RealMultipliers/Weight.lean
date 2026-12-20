import RealMultipliers.Necessary

/-! A forward product and its loss on a weighted cycle. A telescoping
identity works with an arbitrary test placed at the right endpoint. -/

noncomputable section
namespace RealMultipliers.Discount
open Finset

variable {p d : ℕ → ℝ} {n i j k : ℕ}

structure Cycle (n : ℕ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  small : ∀ i, p i ≤ 1
  period : ∀ i, p (n+i) = p i

def trail (p : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => p i * trail p (i+1) k

/-- The first letter creates the loss, all k following letters discount it. -/
def charge (p : ℕ → ℝ) (i k : ℕ) : ℝ :=
  (1-p i) * trail p (i+1) k

def budget (n : ℕ) (p d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range n, trail p (i+1) k * d (i+k)

theorem shift_one {f : ℕ → ℝ} (h : f n = f 0) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
  have e := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  rw [h] at e
  exact add_right_cancel e

namespace Cycle
variable (hp : Cycle n p)
include hp

theorem periodic (i k : ℕ) : trail p (n+i) k = trail p i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [trail, trail, hp.period, Nat.add_assoc, ih]

theorem trail_nonneg (i k : ℕ) : 0 ≤ trail p i k := by
  induction k generalizing i with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (hp.nonneg i) (ih _)

theorem decreasing (i : ℕ) (h : j ≤ k) : trail p i k ≤ trail p i j := by
  induction k generalizing i j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ k ih =>
    cases j with
    | zero =>
      rw [trail]
      exact mul_le_one₀ (hp.small i) (hp.trail_nonneg _ _) (ih (i := i+1) (Nat.zero_le k))
    | succ j =>
      rw [trail, trail]
      exact mul_le_mul_of_nonneg_left (ih (i+1) (Nat.le_of_succ_le_succ h)) (hp.nonneg i)

theorem charge_nonneg (i k : ℕ) : 0 ≤ charge p i k :=
  mul_nonneg (sub_nonneg.mpr (hp.small _)) (hp.trail_nonneg _ _)

theorem charge_decreasing (i : ℕ) (h : j ≤ k) : charge p i k ≤ charge p i j :=
  mul_le_mul_of_nonneg_left (hp.decreasing _ h) (sub_nonneg.mpr (hp.small _))

theorem budget_nonneg (hd : Cycle n d) (k : ℕ) : 0 ≤ budget n p d k :=
  sum_nonneg fun _ _ => mul_nonneg (hp.trail_nonneg _ _) (hd.nonneg _)

theorem charge_sum (hd : Cycle n d) (k : ℕ) :
    ∑ i ∈ range n, charge p i k * d (i+k) =
      budget n p d k - budget n p d (k+1) := by
  have h : ∑ i ∈ range n, trail p i (k+1) * d (i+k) = budget n p d (k+1) := by
    have e := shift_one (n := n) (f := fun i => trail p i (k+1) * d (i+k)) (by
      simpa only [Nat.zero_add, hd.period] using
        congrArg (fun x => x * d k) (by simpa using hp.periodic 0 (k+1)))
    simpa only [budget, Nat.succ_add, Nat.add_succ] using e.symm
  rw [← h]
  unfold budget
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [charge, trail]
  ring

theorem total (hd : Cycle n d) (k : ℕ) :
    ∑ j ∈ range k, ∑ i ∈ range n, charge p i j * d (i+j) ≤ ∑ i ∈ range n, d i := by
  simp_rw [hp.charge_sum hd]
  rw [sum_range_sub']
  exact (sub_le_self _ (hp.budget_nonneg hd k)).trans (by simp [budget, trail])

theorem area (k : ℕ) :
    (k+1 : ℕ) * (∑ i ∈ range n, charge p i k) ≤ (n : ℝ) := by
  have h : Cycle n (fun _ => 1) := ⟨fun _ => zero_le_one, fun _ => le_rfl, fun _ => rfl⟩
  have e := hp.total h (k+1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at e
  calc
    _ = ∑ _j ∈ range (k+1), ∑ i ∈ range n, charge p i k := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range (k+1), ∑ i ∈ range n, charge p i j := by
      exact sum_le_sum fun j hj => sum_le_sum fun i _ =>
        hp.charge_decreasing i (Nat.le_of_lt_succ (mem_range.mp hj))
    _ ≤ n := e

/-- Every changed window has a witness among its letters. The estimate has
no loss depending on the window length, even with multiple revolutions. -/
theorem localized (hd : Cycle n d) (k : ℕ) {e : ℕ → ℝ}
    (he : ∀ i < n, e i ≤ 1)
    (hw : ∀ i < n, 0 < e i → ∃ j ≤ k, d (i+j) = 1) :
    ∑ i ∈ range n, charge p i k * e i ≤
      min ((n : ℝ) / (k+1 : ℕ)) (∑ i ∈ range n, d i) := by
  apply le_min
  · apply le_trans (b := ∑ i ∈ range n, charge p i k)
    · exact sum_le_sum fun i hi =>
        mul_le_of_le_one_right (hp.charge_nonneg _ _) (he i (mem_range.mp hi))
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hp.area k
  · apply le_trans _ (hp.total hd (k+1))
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    have hn : ∀ j ∈ range (k+1), 0 ≤ charge p i j * d (i+j) :=
      fun j _ => mul_nonneg (hp.charge_nonneg i j) (hd.nonneg _)
    by_cases hh : 0 < e i
    · obtain ⟨j, hj, ha⟩ := hw i (mem_range.mp hi) hh
      apply le_trans _ (single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le hj)))
      rw [ha, mul_one]
      exact (mul_le_of_le_one_right (hp.charge_nonneg _ _) (he _ (mem_range.mp hi))).trans
        (hp.charge_decreasing _ hj)
    · exact (mul_nonpos_of_nonneg_of_nonpos (hp.charge_nonneg _ _) (le_of_not_gt hh)).trans
        (sum_nonneg hn)

end Cycle
end RealMultipliers.Discount
