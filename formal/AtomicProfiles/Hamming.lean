import AtomicProfiles.Words

/-! A scale-dependent Hamming weight which pays the reciprocal profile
coefficient while giving exponentially many words. -/

noncomputable section
namespace AtomicProfiles
open Real

def load (m j : ℕ) := max 1 (m / (2*(j+1)))

def rate (m j : ℕ) := min 1 (((j:ℝ)+1)/m)

theorem load_bounds {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    0 < load m j ∧ 2 * load m j ≤ m ∧ m ≤ 4 * (j+1) * load m j ∧
    rate m j * load m j ≤ 1 := by
  have h₁ : 1 ≤ load m j := le_max_left _ _
  have h₂ : m / (2*(j+1)) ≤ load m j := le_max_right _ _
  have h₃ := Nat.lt_mul_div_succ m (show 0 < 2*(j+1) by omega)
  have hh : m ≤ 4 * (j+1) * load m j := by
    have h₄ := Nat.mul_le_mul_left (2*(j+1)) (show m/(2*(j+1))+1 ≤ 2*load m j by omega)
    linarith only [h₃,h₄]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  refine ⟨h₁,?_,hh,?_⟩
  · have h₄ := Nat.mul_div_le m (2*(j+1))
    unfold load
    rcases le_total 1 (m/(2*(j+1))) with h|h
    · rw [max_eq_right h]
      nlinarith only [h₄, Nat.zero_le (j * (m/(2*(j+1))))]
    · rw [max_eq_left h]
      simpa using hm
  · rcases le_total 1 (m/(2*(j+1))) with h|h
    · have h₄ := Nat.mul_div_le m (2*(j+1))
      have h₅ : (j+1)*load m j ≤ m := by
        rw [load, max_eq_right h]
        linarith only [h₄, Nat.zero_le m]
      apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
      rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul]
      exact_mod_cast h₅
    · rw [load, max_eq_left h, Nat.cast_one, mul_one]
      exact min_le_left _ _

theorem large_word_set {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    (m:ℝ)/8 ≤ log ((m*2^j).choose (load m j)) := by
  obtain ⟨hk,hk',hh,_⟩ := load_bounds hm j
  have h₁ : load m j * 2^(j+1) ≤ m*2^j := by
    rw [pow_succ', ← mul_assoc, mul_comm (load m j)]
    exact Nat.mul_le_mul_right _ hk'
  have h₂ : (2:ℝ)^(j+1) ≤ ((m*2^j:ℕ):ℝ)/(load m j) :=
    (le_div_iff₀' (by positivity)).mpr (by exact_mod_cast h₁)
  have h₃ := log_le_log (by positivity) h₂
  rw [log_pow, Nat.cast_succ] at h₃
  have h₄ := mul_le_mul_of_nonneg_left log_two_half
    (show 0 ≤ (j:ℝ)+1 by positivity)
  have h₅ : load m j ≤ m*2^j := by
    exact (show load m j ≤ m by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : (m:ℝ) ≤ 4*((j:ℝ)+1)*load m j := by exact_mod_cast hh
  linarith only [hc, log_choose_lower hk h₅,
    mul_le_mul_of_nonneg_left (h₄.trans h₃) (Nat.cast_nonneg (load m j) : (0:ℝ) ≤ _)]

end AtomicProfiles
