import EntropyIncidence.Minorant

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {p : ι → ℝ} {i : ι} {a q : ℝ}

theorem Law.atom_bound (hp : Law p) (ha : 0 < a) (h : a ≤ p i) (hq : 1 < q) :
    renyi q p ≤ (1 + 1 / (q-1)) * (-log a) := by
  have hi := ha.trans_le h
  have part : p i * exp ((1-q)*(-log (p i))) ≤ powerSum q p := by
    exact Finset.single_le_sum (f := fun j => p j * exp ((1-q)*(-log (p j))))
      (fun j _ => mul_nonneg (hp.nonneg j) (exp_pos _).le) (Finset.mem_univ i)
  rw [renyi, if_neg hq.ne', div_le_iff_of_neg (sub_neg.mpr hq)]
  calc
    _ = q * log a := by
      have hq' := sub_ne_zero.mpr hq.ne'
      field_simp
      ring
    _ ≤ q * log (p i) :=
      mul_le_mul_of_nonneg_left (log_le_log ha h) (zero_le_one.trans hq.le)
    _ = log (p i * exp ((1-q)*(-log (p i)))) := by
      rw [log_mul hi.ne' (exp_pos _).ne', log_exp]
      ring
    _ ≤ _ := log_le_log (mul_pos hi (exp_pos _)) part

theorem atom_infinity (ha : 0 < a) (h : a ≤ p i) :
    entropy none p ≤ -log a := by
  exact neg_le_neg (log_le_log ha (h.trans (le_peak p i)))

end EntropyIncidence
