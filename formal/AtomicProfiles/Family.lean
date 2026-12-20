import AtomicProfiles.WordLaw

/-! Sparse words at scale i for a fixed target exponent m. -/

noncomputable section
namespace AtomicProfiles
open Finset MeasureTheory SpectralThresholds Real

def family (b m i : ℕ) := wordLaw b (m*2^i) (load m i)

variable {b m : ℕ}

lemma load_lt (hm : 2 ≤ m) (i : ℕ) : load m i < m*2^i := by
  have h := (load_bounds hm i).2.1
  have hm' : m ≤ m*2^i := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem sparse_misses (hb : 2 ≤ b) (hm : 2 ≤ m)
    (A : Finset Torus) (ha : (A.card:ℝ) ≤ exp (m/16:ℝ)) (i : ℕ) :
    ENNReal.ofReal (1 - exp (-1/8)) ≤ family b m i (A : Set Torus)ᶜ := by
  have hs := wordSet_size hb (load_lt hm i)
  have hpos := Nat.choose_pos (load_lt hm i).le
  apply uniform_missed
  · rw [hs]
    exact hpos
  · rw [hs]
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    apply ha.trans
    conv_rhs =>
      rhs
      rw [← exp_log (by positivity : (0:ℝ) < (m*2^i).choose (load m i))]
    rw [← exp_add, exp_le_exp]
    linarith only [hm', large_word_set hm i]

end AtomicProfiles
