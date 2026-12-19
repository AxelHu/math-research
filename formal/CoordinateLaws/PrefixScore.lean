import CoordinateLaws.TangentScore

/-! Above order one a complete superlevel set of fibre sizes dominates
each nonempty subtable. Equal-sized fibres are never split. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def fullPrefix (c : ι → ℕ) (k : ℕ) (i : ι) : ℕ := if k ≤ c i then c i else 0

omit [Fintype ι] in
theorem prefix_le (c : ι → ℕ) (k : ℕ) (i : ι) : fullPrefix c k i ≤ c i := by
  unfold fullPrefix
  split <;> simp

def cutoff (q m : ℝ) : ℕ := ⌈exp ((m * (q - 1) - 1) / (q - 1))⌉₊

theorem cutoff_pos (q m : ℝ) : 0 < cutoff q m := Nat.ceil_pos.mpr (exp_pos _)

theorem cutoff_test {q : ℝ} (hq : 1 < q) (m : ℝ) {n : ℕ} (hn : 0 < n) :
    cutoff q m ≤ n ↔ 0 ≤ 1 + (q - 1) * (log (n : ℝ) - m) := by
  rw [cutoff, Nat.ceil_le, ← le_log_iff_exp_le (Nat.cast_pos.mpr hn),
    div_le_iff₀ (sub_pos.mpr hq)]
  constructor <;> intro h <;> linarith only [h]

theorem gain_prefix {q : ℝ} (hq : 1 < q) (m : ℝ) {n c : ℕ} (hn : n ≤ c) :
    gain q m n ≤ gain q m (if cutoff q m ≤ c then c else 0) := by
  by_cases hc : c = 0
  · subst c
    simp [Nat.eq_zero_of_le_zero hn]
  have hcp := Nat.pos_of_ne_zero hc
  by_cases hz : n = 0
  · subst n
    rw [gain_zero]
    split
    · next hk => exact mul_nonneg (Nat.cast_nonneg _) ((cutoff_test hq m hcp).mp hk)
    · exact (gain_zero q m).symm.le
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hnc : (n : ℝ) ≤ c := Nat.cast_le.mpr hn
  have hmono := mul_le_mul_of_nonneg_left
    (sub_le_sub (log_le_log hp hnc) (le_refl m)) (sub_nonneg.mpr hq.le)
  have hstep : gain q m n ≤ (n : ℝ) * (1 + (q - 1) * (log (c : ℝ) - m)) :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hmono) hp.le
  split
  · next hk =>
    exact hstep.trans (mul_le_mul_of_nonneg_right hnc ((cutoff_test hq m hcp).mp hk))
  · next hk =>
    rw [gain_zero]
    exact hstep.trans (mul_nonpos_of_nonneg_of_nonpos hp.le
      (lt_of_not_ge (mt (cutoff_test hq m hcp).mpr hk)).le)

theorem prefix_improves {q : ℝ} (hq : 1 < q) {c d : ι → ℕ}
    (h : ∀ i, d i ≤ c i) (hd : 0 < mass d) :
    let k := cutoff q (meanLog d)
    0 < k ∧ 0 < mass (fullPrefix c k) ∧ score q c d ≤ score q c (fullPrefix c k) :=
  ⟨cutoff_pos _ _, improve (zero_le_one.trans hq.le) c hd
    (fun i => gain_prefix hq (meanLog d) (h i))⟩

end CoordinateLaws.Optimal
