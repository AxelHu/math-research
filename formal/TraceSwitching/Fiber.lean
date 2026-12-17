import TraceSwitching.Carry

/-! Missing intervals for the indicator of a trace-quotient fiber. -/

namespace TraceSwitching

/-- The positive and negative masses on four positions cannot
exceed the corresponding total masses. -/
def Fits (q a b c d : ℤ) : Prop :=
  max 0 a + max 0 b + max 0 c + max 0 d < q ∧
  max 0 (-a) + max 0 (-b) + max 0 (-c) + max 0 (-d) < q

/-- The incoming carry is u, the outgoing carry v. -/
theorem digit (q x u v : ℤ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    x ≤ x+u-q*v ∨ x+u-q*v ≤ x+1-q := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
  · rw [mul_zero]; omega
  · rw [mul_one]; omega

theorem gap (q d j a b c f : ℤ) (hq : 8 ≤ q) (hd : q ≤ 2*d ∧ 2*d ≤ q+1)
    (hj : q-d ≤ j ∧ j ≤ 2*q-2*d-3)
    (A : d ≤ a ∨ a ≤ d+1-q)
    (B : d ≤ b ∨ b ≤ d+1-q)
    (C : d ≤ c ∨ c ≤ d+1-q)
    (F : j ≤ f ∨ f ≤ j+1-q) : ¬ Fits q a b c f := by
  unfold Fits
  omega

theorem width (q d : ℤ) (hq : 8 ≤ q) (hd : q ≤ 2*d ∧ 2*d ≤ q+1) :
    q ≤ 7*((2*q-2*d-3) - (q-d) + 1) := by omega

theorem four (k₀ k₁ k₂ k₃ k₄ : ℤ)
    (a : 0 ≤ k₀ ∧ k₀ ≤ 1) (b : 0 ≤ k₁ ∧ k₁ ≤ 1)
    (c : 0 ≤ k₂ ∧ k₂ ≤ 1) (d : 0 ≤ k₃ ∧ k₃ ≤ 1) :
    ¬ Fits 4 (2+k₀-4*k₁) (2+k₁-4*k₂) (1+k₂-4*k₃) (2+k₃-4*k₄) := by
  unfold Fits
  omega

/-- In a balanced odd base the total absolute weight cannot fall. -/
theorem minimal {I : Type*} [Fintype I] (p : Equiv.Perm I) {h : ℤ}
    (ht : 1 ≤ h) (v c : I → ℤ) (bound : ∀ i, -h ≤ v i ∧ v i ≤ h) :
    ∑ i, |v i| ≤ ∑ i, |v i + (2*h+1)*c i - c (p i)| := by
  rw [← sub_nonneg, ← total]
  exact Finset.sum_nonneg fun i _ =>
    add_nonneg (balanced ht _ _ (bound i)).1 (nonnegative _ _)

/-- A balanced odd-base word at the weight cap with all its
nonzero digits positive cannot tie when at least one digit is zero. -/
theorem odd_gap {I : Type*} [Fintype I] (p : Equiv.Perm I)
    (cycle : ∀ x y, ∃ n : ℕ, (p^[n]) x = y)
    {h : ℤ} (ht : 1 ≤ h) (v c : I → ℤ) (bound : ∀ i, 0 ≤ v i ∧ v i ≤ h)
    (zero : ∃ i, v i = 0)
    (budget : ∑ i, |v i + (2*h+1)*c i - c (p i)| ≤ ∑ i, |v i|) :
    ∀ i, c i = 0 := by
  have H := local_rule p ht v c (fun i => ⟨by have := bound i; omega, (bound i).2⟩) budget
  have aux : ∀ i, c (p i) < 0 → c i < 0 := by
    intro i hi
    have hx := (H i).2.2 hi
    have := bound i
    omega
  obtain ⟨j,hj⟩ := zero
  intro i
  have x := (H i).1
  have y := bound i
  suffices ¬c i < 0 by omega
  obtain ⟨n,rfl⟩ := cycle j i
  clear x y
  induction n with
  | zero =>
    change ¬ c j < 0
    have := (H j).1
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun neg => ih (aux _ neg)

end TraceSwitching
