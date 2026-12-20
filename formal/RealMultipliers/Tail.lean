import RealMultipliers.LogGap
import RealMultipliers.WindowFacts
import Mathlib.Tactic.GCongr

/-! Keep the exact exponential rate despite the linear growth of the number
of possible changed starts. -/
noncomputable section
namespace RealMultipliers
open Blocks
variable {α : Type*} {q A : ℝ} {n m : ℕ}

theorem LogGap.products [DecidableEq α] (P : α → ℂ) {x y : List α}
    (he : x.length = y.length) (hx : ∀ a ∈ x, LogGap (P a) 1 A)
    (hy : ∀ a ∈ y, LogGap (P a) 1 A) :
    LogGap (x.map P).prod (y.map P).prod (changes x y * (2 * A)) := by
  induction x generalizing y with
  | nil =>
    have h : y = [] := by simpa using he.symm
    subst y
    simpa [changes] using (LogGap.refl 1)
  | cons a x ih =>
    cases y with
    | nil => simp at he
    | cons b y =>
      have ht := ih (y := y) (by simpa using he)
        (fun c hc => hx c (List.mem_cons_of_mem _ hc))
        (fun c hc => hy c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.prod_cons, changes_cons]
      by_cases hab : a = b
      · subst b
        simpa using (LogGap.refl (P a)).mul ht
      · have hh := (hx _ List.mem_cons_self).trans (hy _ List.mem_cons_self).symm
        rw [← two_mul] at hh
        rw [if_neg hab, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact hh.mul ht

def affected (n m k : ℕ) : ℝ := (min n (k*m) : ℕ)

def allowance (n m : ℕ) (q A : ℝ) (k : ℕ) : ℝ :=
  2 * A * q ^ k / (1 - q) * (affected n m (k+1) + m / (1 - q))

theorem affected_succ (n m k : ℕ) :
    affected n m (k+1) ≤ affected n m k + m := by
  unfold affected
  exact_mod_cast (show min n ((k+1)*m) ≤ min n (k*m)+m by rw [Nat.succ_mul]; omega)

theorem allowance_nonnegative (hq : 0 < q) (hs : q < 1) (hA : 0 < A) (n m k : ℕ) :
    0 ≤ allowance n m q A k := by
  have : 0 < 1-q := sub_pos.mpr hs
  unfold allowance affected
  positivity

theorem allowance_step (hq : 0 < q) (hs : q < 1) (hA : 0 < A) (n m k : ℕ) :
    affected n m (k+2) * (2 * (A * q ^ k)) + allowance n m q A (k+1) ≤
      allowance n m q A k := by
  have hd := sub_pos.mpr hs
  have ht := affected_succ n m (k+1)
  have he := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2*A*q^k/(1-q) by positivity)
  unfold allowance
  rw [pow_succ]
  apply sub_nonneg.mp
  convert sub_nonneg.mpr he using 1
  field_simp
  ring

theorem allowance_upper (hq : 0 < q) (hs : q < 1) (hA : 0 < A)
    (hm : m ≤ n) (k : ℕ) :
    allowance n m q A k ≤
      (2*A/(1-q) * (1 + 1/(1-q))) * affected n m (k+1) * q ^ k := by
  have hd := sub_pos.mpr hs
  have ht : (m : ℝ) ≤ affected n m (k+1) := by
    unfold affected
    exact_mod_cast (le_min hm (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
  unfold allowance
  apply le_trans (b := 2 * A * q ^ k / (1-q) *
    (affected n m (k+1) + affected n m (k+1) / (1-q)))
  · gcongr
  · exact le_of_eq (by ring)

end RealMultipliers
