import TraceSwitching.Carry

/-! Even bases: charge at most two units of slack, then check the
two possible cyclic patterns of the four marked digits. -/

namespace TraceSwitching

def bonus (t x : ℤ) : ℤ := if |x| = t then 1 else 0

/-- A carry not allowed in the four-position argument costs at least
three units after adding the two single-digit bonuses. -/
theorem tariff (t x z : ℤ) (ht : 2 ≤ t) (hx : -t ≤ x ∧ x ≤ t) :
    0 ≤ debit (2*t) x z + bonus t x ∧
    (debit (2*t) x z + bonus t x ≤ 2 →
      z = 0 ∨ (z = 1 ∧ x ≤ 1-t) ∨ (z = -1 ∧ t-1 ≤ x)) := by
  by_cases hc : 2 ≤ z ∨ z ≤ -2
  · have H := units (2*t) x z (by omega) hc
    unfold bonus
    split <;> rw [absv] at * <;> omega
  have : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases this with rfl | rfl | rfl
  · simp [debit, bonus]
    split <;> omega
  · unfold debit bonus
    rw [mul_one, abs_of_pos (show (0:ℤ) < 1 by omega),
      abs_of_pos (show 0 < x + 2*t by omega), absv]
    split <;> omega
  · unfold debit bonus
    rw [mul_neg, mul_one, abs_of_neg (show (-1:ℤ) < 0 by omega),
      abs_of_neg (show x + -(2*t) < 0 by omega), absv]
    split <;> omega

theorem restriction {I : Type*} [Fintype I] (p : Equiv.Perm I)
    (t : ℤ) (ht : 2 ≤ t) (v c : I → ℤ)
    (bound : ∀ i, -t ≤ v i ∧ v i ≤ t)
    (two : ∑ i, bonus t (v i) = 2)
    (budget : ∑ i, |v i + 2*t*c i - c (p i)| ≤ ∑ i, |v i|) (j : I) :
    c j = 0 ∨ (c j = 1 ∧ v j ≤ 1-t) ∨ (c j = -1 ∧ t-1 ≤ v j) := by
  let f := fun i => cost (2*t) (v i) (c i) (c (p i)) + bonus t (v i)
  have H : ∑ i, f i ≤ 2 := by
    unfold f
    rw [Finset.sum_add_distrib, two]
    exact add_le_of_nonpos_left (cheap p (2*t) v c budget)
  have pos : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ f i := by
    intro i _
    dsimp only [f, cost]
    have := (tariff t (v i) (c i) ht (bound i)).1
    have := nonnegative (v i + 2*t*c i) (c (p i))
    omega
  have h := (Finset.single_le_sum pos (Finset.mem_univ j)).trans H
  dsimp only [f, cost] at h
  have := nonnegative (v j + 2*t*c j) (c (p j))
  exact (tariff t (v j) (c j) ht (bound j)).2 (by omega)

/-- The four carries in the order negative high, negative low,
positive high, positive low. L counts the extra costs of all edges. -/
def Four (a b c d L : ℤ) : Prop :=
  (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
  (c = 0 ∨ c = -1) ∧ (d = 0 ∨ d = -1) ∧
  a+b+c+d = 0 ∧ 0 ≤ L ∧ -a+b+c-d+L ≤ 0

theorem even_blocks (a b c d L : ℤ) (f : Four a b c d L)
    (miss : a = 1 → b = 0 → 2 ≤ L)
    (miss' : c = -1 → d = 0 → 2 ≤ L)
    (both : a = 1 → c = -1 → b = 0 → d = 0 → 4 ≤ L)
    (endrun : b = 1 → d = -1 → 2 ≤ L) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  unfold Four at f
  omega

theorem even_adjacent (a b c d L : ℤ) (f : Four a b c d L)
    (miss : c = -1 → 2 ≤ L)
    (both : a = 1 → c = -1 → 4 ≤ L)
    (wrap : a = 1 → d = -1 → 2 ≤ L) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  unfold Four at f
  omega

end TraceSwitching
