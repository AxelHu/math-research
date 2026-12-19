import CoordinateLaws.Table

/-! A supporting inequality for the log score of a nonempty subtable.
For fixed input d the comparison on the right splits over the fibres.
The auxiliary sum also certifies that the improved table is nonempty. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def gain (q m : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (1 + (q - 1) * (log n - m))

@[simp] theorem gain_zero (q m : ℝ) : gain q m 0 = 0 := by
  simp [gain]

theorem sum_gain (q m : ℝ) {d : ι → ℕ} (hd : 0 < mass d) :
    ∑ i, gain q m (d i) = mass d * (1 + (q - 1) * (meanLog d - m)) := by
  calc
    _ = ∑ i, ((d i : ℝ) + (q - 1) * ((d i : ℝ) * log (d i) - (d i : ℝ) * m)) := by
      apply sum_congr rfl
      intro i _
      unfold gain
      ring
    _ = mass d + (q - 1) * (meanLog d * mass d - mass d * m) := by
      rw [meanLog_mul hd, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul]
      rfl
    _ = _ := by ring

theorem gain_nonempty {q m : ℝ} {e : ι → ℕ}
    (h : 0 < ∑ i, gain q m (e i)) : 0 < mass e := by
  by_contra he
  have hz : ∀ i, e i = 0 := fun i =>
    Nat.eq_zero_of_not_pos fun hi => he (mass_pos hi)
  simp [hz] at h

theorem improve {q : ℝ} (hq : 0 ≤ q) (c : ι → ℕ) {d e : ι → ℕ}
    (hd : 0 < mass d)
    (h : ∀ i, gain q (meanLog d) (d i) ≤ gain q (meanLog d) (e i)) :
    0 < mass e ∧ score q c d ≤ score q c e := by
  have hs : mass d ≤ ∑ i, gain q (meanLog d) (e i) := by
    have hsum := sum_le_sum (s := univ) (fun i _ => h i)
    simpa only [sum_gain q _ hd, sub_self, mul_zero, add_zero, mul_one] using hsum
  have he := gain_nonempty (hd.trans_le hs)
  rw [sum_gain q _ he, mul_comm (mass e)] at hs
  have hratio := (div_le_iff₀ he).mpr hs
  have hlog := log_le_sub_one_of_pos (div_pos hd he)
  rw [log_div hd.ne' he.ne'] at hlog
  refine ⟨he, ?_⟩
  rw [score_eq, score_eq]
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 1 + q)).mpr
  linarith only [hratio, hlog]

end CoordinateLaws.Optimal
