import EntropyIncidence.Column
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {A : Fin 3 → ι → ℝ} {B : Fin 3 → κ → ℝ} {C K M p : ℝ}

def sizes (C K : ℝ) (i : Fin 3) := if i = 0 then C*K else C

theorem sizes_sum (hC : 1 ≤ C) (hK : 1 ≤ K) : ∑ i, sizes C K i ≤ (3*C)*K := by
  have h := mul_le_mul_of_nonneg_left hK (zero_le_one.trans hC)
  rw [Fin.sum_univ_three]
  norm_num [sizes, show (2 : Fin 3) ≠ 0 by decide]
  linarith

theorem reading_left (hA : Joint A)
    (hsize : ∀ i, ((active (A i)).card : ℝ) ≤ sizes C K i)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hp : rows A 1 = p) :
    shannon (cols A) ≤ (1-p) * log K + log (3*C) := by
  have c := zero_lt_one.trans_le hC
  have k := zero_lt_one.trans_le hK
  have hl := hA.shannon_column hsize (by intro i; unfold sizes; split <;> positivity)
  have hu := hA.rowLaw.shannon_size (show (0 : ℝ) < 3 by norm_num)
    (by simp)
  have hs := hA.rowLaw.sum
  rw [Fin.sum_univ_three] at hs hl
  norm_num [sizes, show (2 : Fin 3) ≠ 0 by decide, log_mul c.ne' k.ne'] at hl
  rw [log_mul (by norm_num : (3 : ℝ) ≠ 0) c.ne']
  have hh : rows A 0 ≤ 1-p := by linarith only [hp, hs, hA.rowLaw.nonneg 2]
  linarith only [hl, hu, congrArg (fun x => x * log C) hs,
    mul_le_mul_of_nonneg_right hh (log_nonneg hK)]

theorem reading_right (hB : Joint B) (hC : 1 ≤ C) (hK : 1 ≤ K) (hM : K ≤ M)
    (hp : rows B 1 = p) (hr : rows B 2 ≤ 1/K) (ho : ∀ j, B 0 j ≤ C/K)
    (hb : ∀ j, B 1 j ≤ p*(C/M)) (j : κ) :
    cols B j ≤ (3*C)/K := by
  have c := zero_lt_one.trans_le hC
  have k := zero_lt_one.trans_le hK
  have h0 := ho j
  have h1 : B 1 j ≤ C/K := calc
    _ ≤ p*(C/M) := hb j
    _ ≤ 1*(C/M) := mul_le_mul_of_nonneg_right (hp ▸ hB.rowLaw.le_one 1)
      (div_nonneg c.le (k.le.trans hM))
    _ ≤ C/K := by rw [one_mul]; exact div_le_div_of_nonneg_left c.le k hM
  have h2 : B 2 j ≤ C/K := calc
    _ ≤ rows B 2 := Finset.single_le_sum (f := B 2) (fun x _ => hB.nonneg 2 x)
      (Finset.mem_univ j)
    _ ≤ 1/K := hr
    _ ≤ C/K := div_le_div_of_nonneg_right hC k.le
  rw [cols, Fin.sum_univ_three, mul_div_assoc]
  linarith only [h0, h1, h2]

end EntropyIncidence
