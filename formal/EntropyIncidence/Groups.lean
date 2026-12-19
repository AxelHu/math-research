import EntropyIncidence.Triple

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {A : Fin 3 → ι → ℝ} {B : Fin 3 → κ → ℝ} {C K M p : ℝ}

/-- The old, new and future rows on each reading are not required to have
disjoint supports. The row containing the new batch has mass p on both sides. -/
theorem three_groups (hA : Joint A) (hB : Joint B)
    (hsize : ∀ i, ((active (A i)).card : ℝ) ≤ sizes C K i)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hM : K ≤ M) (hp : 0 < p)
    (ha : rows A 1 = p) (hb : rows B 1 = p) (hr : rows B 2 ≤ 1/K)
    (hold : ∀ j, B 0 j ≤ C/K) (hnew : ∀ j, B 1 j ≤ p*(C/M))
    {o : Option ℝ} (ho : Allowed o) :
    min (p*log K) (p*log M - log K) - log (9*C^2)
      ≤ entropy o (cols B) - entropy o (cols A) := by
  have c := zero_lt_one.trans_le hC
  have k := zero_lt_one.trans_le hK
  have m := k.trans_le hM
  have h3 : 0 < 3*C := by positivity
  have hex : log (9*C^2) = log (3*C) + log (3*C) := by
    rw [← log_mul h3.ne' h3.ne', show 9*C^2 = (3*C)*(3*C) by ring]
  rw [hex]
  have hh := hB.colLaw.entropy_floor (reading_right hB hC hK hM hb hr hold hnew) o
  rw [log_div h3.ne' k.ne'] at hh
  have hu := reading_left hA hsize hC hK ha
  have hhigh : entropy o (cols A) ≤ shannon (cols A) →
      p*log K - (log (3*C) + log (3*C)) ≤ entropy o (cols B) - entropy o (cols A) := by
    intro h
    linarith only [hu, hh, h]
  have hmin := min_le_left (p*log K) (p*log M - log K)
  have hmin' := min_le_right (p*log K) (p*log M - log K)
  cases o with
  | none =>
    linarith only [hmin, hhigh hA.colLaw.min_le_shannon]
  | some q =>
    rcases le_total 1 q with hq|hq
    · linarith only [hmin, hhigh (hA.colLaw.shannon_upper hq)]
    have hs := hA.colLaw.support_bound (mul_pos h3 k)
      ((colSupport hsize).trans (sizes_sum hC hK)) ho
    rw [log_mul h3.ne' k.ne'] at hs
    have hl (j : κ) : B 1 j ≤ cols B j :=
      Finset.single_le_sum (f := fun i => B i j) (fun i _ => hB.nonneg i j)
         (Finset.mem_univ 1)
    have hlow := hB.colLaw.low_minorant hp (div_pos c m) (hB.nonneg 1) hb hl hnew hq
    rw [log_div c.ne' m.ne'] at hlow
    have ht := mul_le_mul_of_nonneg_right (show p ≤ 1 by rw [← hb]; exact hB.rowLaw.le_one 1)
      (log_nonneg hC)
    have hl' : log C ≤ log (3*C) := log_le_log c (by linarith)
    simp only [entropy] at hs ⊢
    linarith only [hs, hlow, ht, hl', hmin']

end EntropyIncidence
