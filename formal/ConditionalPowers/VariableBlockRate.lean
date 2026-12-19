import Mathlib.Tactic

/-! Concatenate variable length gains along the original time axis.
The last incomplete step uses only bounded loss. -/
namespace ConditionalPowers.LawWindows

theorem linear_gain (H : ℝ → ℝ) {s C : ℝ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ H 0) (N : ℕ)
    (hnext : ∀ t, 0 ≤ t → ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ H t + s*m ≤ H (t+m))
    (hlast : ∀ t l : ℝ, 0 ≤ t → t ≤ l → H t - C ≤ H l)
    (l : ℝ) (hl : 0 ≤ l) :
    s*l - (s*N+C) ≤ H l := by
  have walk (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (htl : t ≤ l) (hrem : l-t ≤ (n:ℝ))
      (hh : s*t ≤ H t) : s*l - (s*N+C) ≤ H l := by
    induction n generalizing t with
    | zero =>
      have hN : 0 ≤ s*N := mul_nonneg hs (by positivity)
      have he : l = t := by push_cast at hrem; linarith only [htl,hrem]
      rw [he]
      linarith only [hlast t t ht le_rfl,hh,hN]
    | succ n ih =>
      by_cases h : l-t ≤ (N:ℝ)
      · have hy := mul_le_mul_of_nonneg_left h hs
        linarith only [hy,hh,hlast t l ht htl]
      · obtain ⟨m,hm,hm',hg⟩ := hnext t ht
        have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
        have hm₂ : (m:ℝ) ≤ N := by exact_mod_cast hm'
        apply ih (t+m) (by positivity) (by linarith only [h,hm₂])
        · push_cast at hrem
          linarith only [hrem,hm₁]
        · rw [mul_add]
          exact (add_le_add_left hh _).trans hg
  obtain ⟨n,hn⟩ := exists_nat_ge l
  exact walk n 0 le_rfl hl (by simpa using hn) (by simpa using h₀)

end ConditionalPowers.LawWindows
