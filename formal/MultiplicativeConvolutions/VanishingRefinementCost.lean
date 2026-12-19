import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A fixed initial head followed by arbitrarily small uniform
increments has sublinear total cost through linearly many refinements. -/
noncomputable section
namespace MultiplicativeConvolutions.VanishingRefinementCost
open scoped BigOperators

theorem total_increment_bound (s : ℕ→ℝ) (j₀ L : ℕ) (A ε : ℝ) (hA : 0≤A) (hε : 0≤ε)
    (hAll : ∀ j,s (j+1)-s j≤A) (hTail : ∀ j≥j₀,s (j+1)-s j≤ε) :
    s L-s 0≤(j₀:ℝ)*A+(L:ℝ)*ε := by
  have h₁ (n : ℕ) : s n-s 0≤(n:ℝ)*A := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith only [hAll n,ih]
  by_cases h : L≤j₀
  · have hL : (L:ℝ)≤j₀ := by exact_mod_cast h
    exact (h₁ L).trans ((mul_le_mul_of_nonneg_right hL hA).trans (le_add_of_nonneg_right (by positivity)))
  · have h₂ (k : ℕ) : s (j₀+k)-s j₀≤(k:ℝ)*ε := by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        have hh := hTail (j₀+k) (Nat.le_add_right _ _)
        rw [Nat.add_succ]
        linarith only [hh,ih]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    subst L
    have hk' : (k:ℝ)≤((j₀+k:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left k j₀
    linarith only [h₁ j₀,h₂ k,mul_le_mul_of_nonneg_right hk' hε]

theorem linear_depth_sublinear (s : ℕ→ℕ→ℝ) (K : ℝ) (hK : 0≤K)
    (h : ∀ η>0,∃ j₀ : ℕ,∃ A≥0,∀ n,
      (∀ j,s n (j+1)-s n j≤A) ∧ ∀ j≥j₀,s n (j+1)-s n j≤η) :
    ∀ ε>0,∃ N : ℕ,∀ n≥N,∀ L : ℕ,(L:ℝ)≤K*(n:ℝ)→s n L-s n 0≤ε*(n:ℝ) := by
  intro ε hε
  let η := ε/(2*(K+1))
  have hη : 0<η := div_pos hε (by linarith)
  obtain ⟨j₀,A,hA,hS⟩ := h η hη
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(j₀:ℝ)*A/ε)
  refine ⟨N,fun n hn L hL=>?_⟩
  have hN' : 2*(j₀:ℝ)*A≤(n:ℝ)*ε := (div_le_iff₀ hε).mp (hN.trans (by exact_mod_cast hn))
  have hT := total_increment_bound (s n) j₀ L A η hA hη.le (hS n).1 (hS n).2
  have hKη : K*η≤ε/2 := by
    dsimp only [η]
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hLη := mul_le_mul_of_nonneg_right hL hη.le
  have hKη' := mul_le_mul_of_nonneg_right hKη (Nat.cast_nonneg n)
  nlinarith only [hT,hLη,hKη',hN']

end MultiplicativeConvolutions.VanishingRefinementCost
