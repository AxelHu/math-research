import AtomicProfiles.Weight

/-! Selecting one Hamming weight in a block at a prescribed information level. -/

noncomputable section
namespace AtomicProfiles
open Real

def toll (n : ℕ) (a : ℝ) := 1 + log (n/a)

lemma select_count {n : ℕ} {a : ℝ} (ha : 1 ≤ a) (hn : a ≤ (n:ℝ)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ a ≤ bits n k ∧
      k * toll n a ≤ a + toll n a := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have h1 : 1 ≤ toll n a := le_add_of_nonneg_right (log_nonneg
    ((one_le_div ha').mpr hn))
  have h2 : 0 < toll n a := zero_lt_one.trans_le h1
  let k := ⌈a / toll n a⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos ha' h2)
  have hk' : k ≤ n := Nat.ceil_le.mpr ((div_le_self ha'.le h1).trans hn)
  refine ⟨k,hk,hk',?_,?_⟩
  · rcases le_total a (k:ℝ) with h|h
    · exact h.trans (bits_at_least hk')
    have hb : a ≤ k * toll n a := (div_le_iff₀ h2).mp (Nat.le_ceil _)
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    unfold toll
    exact add_le_add le_rfl (log_le_log (div_pos (ha'.trans_le hn) ha')
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h))
  · have h3 : (k:ℝ) < a / toll n a + 1 := Nat.ceil_lt_add_one (div_pos ha' h2).le
    have h4 := mul_le_mul_of_nonneg_right h3.le h2.le
    rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at h4
    exact h4

lemma toll_upper {n k : ℕ} {a : ℝ} (ha : 1 ≤ a)
    (hk : 0 < k) (hn : k ≤ n) : toll n a ≤ bits n k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hn
  have hp' : 0 < a := zero_lt_one.trans_le ha
  exact (add_le_add le_rfl (log_le_log (div_pos hp hp')
    (div_le_self hp.le ha))).trans (bits_positive hk hn)

lemma cost_eight {Φ : ℝ → ℝ} {D x : ℝ} (h : Doubling Φ D) (hx : 1 ≤ x) :
    Φ (8*x) ≤ D^3 * Φ x := by
  have hD := zero_le_one.trans h.ratio
  rw [show 8*x=2*(2*(2*x)) by ring]
  apply (h.twice _ (by linarith only [hx])).trans
  have h₁ := h.twice (2*x) (by linarith only [hx])
  have h₂ := mul_le_mul_of_nonneg_left (h.twice _ hx) hD
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hD
  linarith only [h₃]

theorem toll_weight {Φ : ℝ → ℝ} {D a : ℝ} {n : ℕ}
    (h : Doubling Φ D) (ha : 1 ≤ a) (hn : a ≤ (n:ℝ)) (ht : toll n a ≤ 8*a) :
    Φ (8*a) * toll n a ≤ 16 * a * D^3 * weight Φ n := by
  obtain ⟨k,hk,hkn,hb,hs⟩ := select_count ha hn
  have hp : 0 ≤ toll n a := zero_le_one.trans
    (le_add_of_nonneg_right (log_nonneg ((one_le_div (zero_lt_one.trans_le ha)).mpr hn)))
  have hD : 0 ≤ D := zero_le_one.trans h.ratio
  have hΦ := (cost_eight h ha).trans (mul_le_mul_of_nonneg_left
    ((h.mono hb).trans (le_weight Φ hk hkn)) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right hΦ hp
  have h₂ : k * toll n a ≤ 16 * a := by linarith only [ha,hs,ht]
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (pow_nonneg hD 3) (weight_nonneg h n))
  linarith only [h₁,h₃]

end AtomicProfiles
