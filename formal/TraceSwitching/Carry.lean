import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed costs for carry vectors on a finite permutation. -/

namespace TraceSwitching
variable {I : Type*} [Fintype I]

theorem absv (x : ℤ) : |x| = max x (-x) := rfl

/-- A carry at the digit itself, before the incoming carry. -/
def debit (q x z : ℤ) := |x + q*z| - |z| - |x|

/-- Extra cost for an incoming carry y. -/
def loss (w y : ℤ) := |w-y| - |w| + |y|

theorem nonnegative (w y : ℤ) : 0 ≤ loss w y := by
  simp only [loss, absv]
  omega

theorem mismatch (w y : ℤ)
    (h : (0 < y ∧ w ≤ 0) ∨ (y < 0 ∧ 0 ≤ w)) : 2 ≤ loss w y := by
  simp only [loss, absv]
  omega

def cost (q x z y : ℤ) := debit q x z + loss (x + q*z) y

theorem total (p : Equiv.Perm I) (q : ℤ) (v c : I → ℤ) :
    ∑ i, cost q (v i) (c i) (c (p i)) =
      ∑ i, |v i + q*c i - c (p i)| - ∑ i, |v i| := by
  simp only [cost, debit, loss, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp p (fun i => |c i|)]
  omega

theorem cheap (p : Equiv.Perm I) (q : ℤ) (v c : I → ℤ)
    (h : ∑ i, |v i + q*c i - c (p i)| ≤ ∑ i, |v i|) :
    ∑ i, cost q (v i) (c i) (c (p i)) ≤ 0 := by
  rw [total]
  exact sub_nonpos.mpr h

theorem units (q x z : ℤ) (hq : 3 ≤ q)
    (hz : 2 ≤ z ∨ z ≤ -2) :
    2*(q-1) - 2*|x| ≤ debit q x z := by
  simp only [debit, absv]
  rcases hz with h | h
  · have hp := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ q - 1 by omega)
    simp only [sub_mul, one_mul, mul_two] at hp
    omega
  · have hp := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ q - 1 by omega)
    simp only [sub_mul, one_mul, mul_neg, mul_two] at hp
    omega

theorem sign (q x z y : ℤ)
    (hm : loss (x + q*z) y = 0) (ha : -q < x ∧ x < q) :
    (0 < y → 0 < z ∨ z = 0 ∧ 0 < x) ∧
    (y < 0 → z < 0 ∨ z = 0 ∧ x < 0) := by
  constructor
  · intro hy
    by_cases hp : 0 < z
    · exact Or.inl hp
    have hx : 0 < x + q*z := by
      by_contra! hl
      have := mismatch (x+q*z) y (Or.inl ⟨hy, hl⟩)
      omega
    by_cases hz : z = 0
    · exact Or.inr ⟨hz, by simpa [hz] using hx⟩
    have ha' := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ q by omega)
    rw [mul_neg, mul_one] at ha'
    omega
  · intro hy
    by_cases hp : z < 0
    · exact Or.inl hp
    have hx : x + q*z < 0 := by
      by_contra! hl
      have := mismatch (x+q*z) y (Or.inr ⟨hy, hl⟩)
      omega
    by_cases hz : z = 0
    · exact Or.inr ⟨hz, by simpa [hz] using hx⟩
    have ha' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ q by omega)
    rw [mul_one] at ha'
    omega

/-- Odd bases: no gain, and equality forces an extreme balanced digit. -/
theorem balanced {h : ℤ} (ht : 1 ≤ h) (x z : ℤ) (bound : -h ≤ x ∧ x ≤ h) :
    0 ≤ debit (2*h+1) x z ∧ (debit (2*h+1) x z = 0 →
      z = 0 ∨ (z = 1 ∧ x = -h) ∨ (z = -1 ∧ x = h)) := by
  by_cases hc : 2 ≤ z ∨ z ≤ -2
  · have D := units (2*h+1) x z (by omega) hc
    rw [absv] at D
    omega
  have : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases this with rfl | rfl | rfl
  · simp [debit]
  · unfold debit
    rw [mul_one, abs_of_pos (show 0 < x + (2*h+1) by omega), abs_of_pos (show (0:ℤ) < 1 by omega), absv]
    omega
  · unfold debit
    rw [mul_neg, mul_one, abs_of_neg (show x + -(2*h+1) < 0 by omega),
      abs_of_neg (show (-1:ℤ) < 0 by omega), absv]
    omega

/-- Necessary conditions for an odd-base tie, local at each digit. -/
def Rule (h x z y : ℤ) : Prop :=
  (z = 0 ∨ (z = 1 ∧ x = -h) ∨ (z = -1 ∧ x = h)) ∧
  (0 < y → 0 < z ∨ z = 0 ∧ 0 < x) ∧
  (y < 0 → z < 0 ∨ z = 0 ∧ x < 0)

theorem local_rule (p : Equiv.Perm I) {h : ℤ} (ht : 1 ≤ h) (v c : I → ℤ)
    (bound : ∀ i, -h ≤ v i ∧ v i ≤ h)
    (budget : ∑ i, |v i + (2*h+1)*c i - c (p i)| ≤ ∑ i, |v i|) (i : I) :
    Rule h (v i) (c i) (c (p i)) := by
  have H := cheap p (2*h+1) v c budget
  have pos : ∀ j ∈ (Finset.univ : Finset I), 0 ≤ cost (2*h+1) (v j) (c j) (c (p j)) :=
    fun j _ => add_nonneg (balanced ht _ _ (bound j)).1 (nonnegative _ _)
  have z := (Finset.sum_eq_zero_iff_of_nonneg pos).mp
    (le_antisymm H (Finset.sum_nonneg pos)) i (Finset.mem_univ i)
  unfold cost at z
  have L := nonnegative (v i + (2*h+1)*c i) (c (p i))
  have D := balanced ht (v i) (c i) (bound i)
  have hi := bound i
  exact ⟨D.2 (by omega), sign (2*h+1) (v i) (c i) (c (p i)) (by omega) (by omega)⟩

end TraceSwitching
