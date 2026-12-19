import CoordinateLaws.Table

/-! Quantitative consequences of the stability inequality. The tail is
an arbitrary finite set of positive integer counts. The four retained
entries may initially include zero padding. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {α : Type*} {s : Finset α} {c : α → ℕ}
variable {T : ℝ} {a : Fin 4 → ℕ} {p : Fin 4 → ℝ}

def tailCost (T : ℝ) (c : α → ℕ) (s : Finset α) : ℝ :=
  ∑ i ∈ s, (c i : ℝ) * (1 + log (T / c i))

def fourDeviation (T : ℝ) (a : Fin 4 → ℕ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ i, |(a i : ℝ) - p i * T|

theorem one_tail_cost {u : ℝ} (hu : 1 ≤ u) (hT : u ≤ T) :
    1 + log T + (u - 1) * log (T / u) ≤ u * (1 + log (T / u)) := by
  have hu' := zero_lt_one.trans_le hu
  rw [log_div (hu'.trans_le hT).ne' hu'.ne']
  linarith only [log_le_sub_one_of_pos hu']

theorem tail_surcharge (hc : ∀ i ∈ s, 1 ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ T) :
    (s.card : ℝ) * (1 + log T) +
      ∑ i ∈ s, ((c i : ℝ) - 1) * log (T / c i) ≤ tailCost T c s := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun i hi => one_tail_cost (hc i hi).1 (hc i hi).2

theorem tail_lower (hc : ∀ i ∈ s, 1 ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ T) :
    (s.card : ℝ) * (1 + log T) ≤ tailCost T c s := by
  apply le_trans _ (tail_surcharge hc)
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i hi
  obtain ⟨hu,hu'⟩ := hc i hi
  exact mul_nonneg (sub_nonneg.mpr hu)
    (log_nonneg ((one_le_div (zero_lt_one.trans_le hu)).mpr hu'))

theorem tail_decomposition {b : ℝ} (hb : 0 < b) (hT : 0 < T)
    (hc : ∀ i ∈ s, 0 < c i) :
    tailCost T c s = (∑ i ∈ s, (c i : ℝ) * log (b / c i)) +
      (∑ i ∈ s, (c i : ℝ)) * (1 + log (T / b)) := by
  rw [tailCost, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' : 0 < (c i : ℝ) := by exact_mod_cast hc i hi
  rw [log_div hT.ne' hi'.ne', log_div hb.ne' hi'.ne', log_div hT.ne' hb.ne']
  ring

theorem deviation_le (T : ℝ) (a : Fin 4 → ℕ) (p : Fin 4 → ℝ) (i : Fin 4) :
    |(a i : ℝ) - p i * T| ≤ fourDeviation T a p :=
  single_le_sum (f := fun j => |(a j : ℝ) - p j * T|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem stability_budget {N K B C η : ℝ} (hη : 0 < η) (hT : 1 ≤ T)
    (hc : ∀ i ∈ s, 1 ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ T)
    (hlarge : B + C < η * T) (hnear : K * T - B ≤ N)
    (hstab : N ≤ K * T + C - η * (fourDeviation T a p + min T (tailCost T c s))) :
    fourDeviation T a p + (s.card : ℝ) * (1 + log T) ≤ (B + C) / η ∧
    fourDeviation T a p ≤ (B + C) / η := by
  have hd : 0 ≤ fourDeviation T a p := sum_nonneg fun _ _ => abs_nonneg _
  have he : tailCost T c s ≤ T := by
    by_contra! h
    rw [min_eq_left h.le] at hstab
    linarith only [hnear, hstab, hlarge, mul_nonneg hη.le hd]
  rw [min_eq_right he] at hstab
  have h : fourDeviation T a p + (s.card : ℝ) * (1 + log T) ≤ (B + C) / η := by
    apply le_trans (add_le_add_right (tail_lower hc) _)
    rw [le_div_iff₀ hη]
    linarith only [hnear, hstab]
  exact ⟨h, le_trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (log_nonneg hT)))) h⟩

theorem four_rigidity {N K B C η : ℝ} (hη : 0 < η) (hT : 1 ≤ T)
    (hc : ∀ i ∈ s, 1 ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ T)
    (hlog : (B + C) / η < 1 + log T) (hp : ∀ i, (B + C) / η < p i * T)
    (hnear : K * T - B ≤ N)
    (hstab : N ≤ K * T + C - η * (fourDeviation T a p + min T (tailCost T c s))) :
    s = ∅ ∧ ∀ i, 0 < a i ∧ |(a i : ℝ) - p i * T| ≤ (B + C) / η := by
  have hlarge : B + C < η * T := by
    rw [mul_comm η, ← div_lt_iff₀ hη]
    linarith only [hlog, log_le_sub_one_of_pos (zero_lt_one.trans_le hT)]
  obtain ⟨hs, hd⟩ := stability_budget hη hT hc hlarge hnear hstab
  constructor
  · by_contra hne
    have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have hd' : 0 ≤ fourDeviation T a p := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [hlog, hs, hd', mul_nonneg (sub_nonneg.mpr hcard)
      (add_nonneg zero_le_one (log_nonneg hT))]
  intro i
  have hi := (deviation_le T a p i).trans hd
  refine ⟨Nat.pos_of_ne_zero ?_, hi⟩
  intro hz
  rw [hz, Nat.cast_zero, zero_sub, abs_neg] at hi
  exact (hp i).not_ge ((le_abs_self _).trans hi)

end CoordinateLaws.Optimal
