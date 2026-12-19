import EntropyIncidence.Cell

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {w : ι → κ → ℝ} {q s m : ℝ}

theorem highBounds (h : Joint w) (U : Finset κ) (s : ℝ) (j : κ) :
    0 ≤ cols (highMass w U s) j ∧ cols (highMass w U s) j ≤ cols w j := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    unfold highMass
    split
    · exact h.nonneg i j
    exact le_rfl
  apply Finset.sum_le_sum
  intro i _
  unfold highMass
  split
  · exact le_rfl
  exact h.nonneg i j

theorem highSupport (w : ι → κ → ℝ) (U : Finset κ) (s : ℝ) :
    active (cols (highMass w U s)) ⊆ U := by
  intro j hj
  rw [mem_active] at hj
  by_contra hn
  simp [cols, highMass, hn] at hj

/-- A power sum bound for a subprobability. It includes the zero-order count. -/
theorem power_bound {v : κ → ℝ} (hv : ∀ j, 0 ≤ v j) (hm : 0 < m)
    (hn : ((active v).card : ℝ) ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    powerSum q v ≤ (∑ j, v j) * exp ((1-q)*(-log (∑ j, v j) + log m)) := by
  rcases eq_or_lt_of_le hq' with he | hg
  · simp [powerSum, he]
  have hb := split_upper hv hq hm hn
  simp only [charge, encode, if_neg hg.ne, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] at hb
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hb
  exact (div_le_div_iff_of_pos_right (sub_pos.mpr hg)).mp hb

def highWeight (w : ι → κ → ℝ) (U : Finset κ) (s : ℝ) := ∑ j, cols (highMass w U s) j

theorem Joint.high_power (h : Joint w) (U : Finset κ) (hm : 0 < m) (hn : (U.card : ℝ) ≤ m)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (s : ℝ) :
    (∑ i, ∑ j, tilt q (cols w j) * highMass w U s i j) ≤
      highWeight w U s * exp ((1-q)*(-log (highWeight w U s) + log m)) := by
  let v := cols (highMass w U s)
  have hv (j : κ) : 0 ≤ v j := (highBounds h U s j).1
  have hs : ((active v).card : ℝ) ≤ m := le_trans
    (Nat.cast_le.mpr (Finset.card_le_card (highSupport w U s))) hn
  apply le_trans _ (power_bound hv hm hs hq hq')
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum, mul_comm]
  change v j * tilt q (cols w j) ≤ v j * tilt q (v j)
  rcases eq_or_lt_of_le (hv j) with he | hj
  · rw [← he, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hj.le
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (neg_le_neg (log_le_log hj (highBounds h U s j).2)) (sub_nonneg.mpr hq'))

end EntropyIncidence
