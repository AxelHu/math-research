import EntropyIncidence.Minorant

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {w : ι → κ → ℝ} {n : ι → ℝ} {m : ℝ}

theorem colSupport (hn : ∀ i, ((active (w i)).card : ℝ) ≤ n i) :
    ((active (cols w)).card : ℝ) ≤ ∑ i, n i := by
  have hs : active (cols w) ⊆ Finset.univ.biUnion (fun i => active (w i)) := by
    intro j hj
    rw [mem_active] at hj
    by_contra he
    have hl (i : ι) (_ : i ∈ Finset.univ) : w i j ≤ 0 := by
      apply le_of_not_gt
      intro hp
      exact he (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (mem_active _ _).mpr hp⟩)
    exact (not_lt.mpr (Finset.sum_nonpos hl)) hj
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  apply le_trans _ (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hn i))
  exact_mod_cast hh

theorem Joint.shannon_column (h : Joint w) (hn : ∀ i, ((active (w i)).card : ℝ) ≤ n i)
    (hp : ∀ i, 0 < n i) :
    shannon (cols w) ≤ shannon (rows w) + ∑ i, rows w i * log (n i) := by
  have hl := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    split_lower (fun i => h.nonneg i j) 1)
  rw [Finset.sum_comm] at hl
  have hu := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    split_upper (h.nonneg i) (zero_le_one : (0 : ℝ) ≤ 1) (hp i) (hn i))
  have hh := hl.trans hu
  simpa only [charge, encode, if_true, rows, cols, shannon, mul_add, Finset.sum_add_distrib] using hh

theorem Law.shannon_size {p : ι → ℝ} (h : Law p) (hm : 0 < m)
    (hn : (Fintype.card ι : ℝ) ≤ m) : shannon p ≤ log m := by
  have h' : (active p).card ≤ Fintype.card ι := Finset.card_le_univ _
  have hc : ((active p).card : ℝ) ≤ m := (Nat.cast_le.mpr h').trans hn
  simpa [renyi] using h.renyi_le hm hc (zero_le_one : (0 : ℝ) ≤ 1)

end EntropyIncidence
