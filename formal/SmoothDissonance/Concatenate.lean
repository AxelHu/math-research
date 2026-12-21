import SmoothDissonance.Windows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A deterministic conversion of short pointwise witnesses to long
windows. Defects are paid only at visited endpoints. The lower bound
b prevents the last step from overshooting the available frequency scale. -/

open Finset
namespace SmoothDissonance.Windows

noncomputable def bill (d : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, d (i+1)

theorem bill_mono (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) : Monotone (bill d) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold bill
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (hd _)

theorem endpoint_cost (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) {j i : ℕ} (hj : j < i) :
    d i ≤ bill d i - bill d j := by
  cases i with
  | zero => omega
  | succ i =>
    have h := bill_mono d hd (show j ≤ i by omega)
    unfold bill at *
    rw [sum_range_succ]
    linarith

/-- The path may jump over multiple bad levels. Only the last index
has to reach the target interval. -/
theorem concatenate (I d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (a : ℝ) {b k n : ℕ} (hk : k < n)
    (hstep : ∀ i, k < i → i ≤ n → ∃ j < i, b ≤ j ∧
      a * ((i:ℝ)-j) ≤ I i - I j + d i) :
    ∃ j, b ≤ j ∧ j ≤ k ∧
      a * ((n:ℝ)-j) ≤ I n - I j + (bill d n - bill d j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hmn, hbm, hm⟩ := hstep n hk le_rfl
    have hc := endpoint_cost d hd hmn
    rcases le_or_gt m k with hmk | hkm
    · exact ⟨m, hbm, hmk, hm.trans (add_le_add_right hc _)⟩
    obtain ⟨j, hbj, hjk, hj⟩ :=
      ih m hmn hkm (fun i hi hi' => hstep i hi (hi'.trans hmn.le))
    refine ⟨j, hbj, hjk, ?_⟩
    rw [show a * ((n:ℝ)-j) = a * ((n:ℝ)-m) + a * ((m:ℝ)-j) by ring]
    linarith

/-- An endpoint lacking a witness can be crossed at the cost of a single
unit of slope, since the information function is nondecreasing. -/
theorem sparse (I : ℕ → ℝ) (hI : Monotone I) (a loss : ℝ) (ha : 0 ≤ a)
    (good : ℕ → Prop) [DecidablePred good] {b k n : ℕ} (hb : b ≤ k) (hk : k < n)
    (hstep : ∀ i, k < i → i ≤ n → good i → ∃ j < i, b ≤ j ∧
      a * ((i:ℝ)-j) ≤ I i - I j)
    (hcost : ∀ j, b ≤ j → j ≤ k →
      bill (fun i => if good i then 0 else a) n -
        bill (fun i => if good i then 0 else a) j ≤ loss * ((n:ℝ)-j)) :
    ∃ j, b ≤ j ∧ j ≤ k ∧ (a-loss) * ((n:ℝ)-j) ≤ I n - I j := by
  let d := fun i => if good i then 0 else a
  have hd (i : ℕ) : 0 ≤ d i := by dsimp [d]; split <;> simp [ha]
  have hs (i : ℕ) (hi : k < i) (hin : i ≤ n) :
      ∃ j < i, b ≤ j ∧ a * ((i:ℝ)-j) ≤ I i - I j + d i := by
    by_cases h : good i
    · obtain ⟨j,hji,hbj,hj⟩ := hstep i hi hin h
      exact ⟨j, hji, hbj, hj.trans (le_add_of_nonneg_right (hd i))⟩
    cases i with
    | zero => omega
    | succ i =>
      refine ⟨i, Nat.lt_succ_self _, by omega, ?_⟩
      simp only [d, if_neg h, Nat.cast_succ, add_sub_cancel_left, mul_one]
      exact le_add_of_nonneg_left (sub_nonneg.mpr (hI (Nat.le_succ _)))
  obtain ⟨j,hbj,hjk,hj⟩ := concatenate I d hd a hk hs
  have hp : bill d n - bill d j ≤ loss * ((n:ℝ)-j) := hcost j hbj hjk
  exact ⟨j,hbj,hjk,by rw [sub_mul]; linarith⟩

end SmoothDissonance.Windows
