import CoordinateLaws.GapPenalty

/-! Explicit tolerances for the finite rounding reduction. The weighted
score approximation and the bounds on the weights are hypotheses.
Integer conclusions involve no rounding of floating-point numbers. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {w d : Fin 3 → ℝ} {j : Fin 3 → ℕ} {v : ℝ}

def weightedLoss (w d : Fin 3 → ℝ) (j : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  w i * (1 + 1/10000 - d i) + (j i : ℝ)

theorem loss_floor (hw : ∀ i, 28/100 ≤ w i ∧ w i ≤ 504/1000)
    (hd : ∀ i, d i ≤ 1 + 2/3 * (j i : ℝ) + 1/10000) (i : Fin 3) :
    664/1000 * (j i : ℝ) ≤ weightedLoss w d j i := by
  have hw' : 0 ≤ w i := by linarith only [(hw i).1]
  unfold weightedLoss
  linarith only [mul_le_mul_of_nonneg_left (hd i) hw',
    mul_le_mul_of_nonneg_right (hw i).2 (Nat.cast_nonneg (j i))]

theorem loss_budget (hsum : ∑ i, w i ≤ 11491/10000)
    (hcost : v ≤ 4 + (∑ i, (w i * d i - (j i : ℝ))) + 1/10000) :
    v + ∑ i, weightedLoss w d j i ≤ 4 + (1 + 1/10000) * (11491/10000) + 1/10000 := by
  have he : ∑ i, weightedLoss w d j i =
      (1 + 1/10000) * (∑ i, w i) - ∑ i, (w i * d i - (j i : ℝ)) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold weightedLoss
    ring
  linarith only [he,hsum,hcost]

theorem rounded_upper (hw : ∀ i, 28/100 ≤ w i ∧ w i ≤ 504/1000)
    (hsum : ∑ i, w i ≤ 11491/10000)
    (hd : ∀ i, d i ≤ 1 + 2/3 * (j i : ℝ) + 1/10000)
    (hcost : v ≤ 4 + (∑ i, (w i * d i - (j i : ℝ))) + 1/10000) :
    v < 515/100 := by
  have hn : 0 ≤ ∑ i, weightedLoss w d j i :=
    sum_nonneg fun i _ => le_trans (by positivity) (loss_floor hw hd i)
  linarith only [hn, loss_budget hsum hcost]

theorem rounded_budget (hw : ∀ i, 28/100 ≤ w i ∧ w i ≤ 504/1000)
    (hsum : ∑ i, w i ≤ 11491/10000)
    (hd : ∀ i, d i ≤ 1 + 2/3 * (j i : ℝ) + 1/10000)
    (hcost : v ≤ 4 + (∑ i, (w i * d i - (j i : ℝ))) + 1/10000)
    (hnear : 2151/1000 ≤ v) : (∑ i, j i) ≤ 4 ∧ ∀ i, |d i| < 10 := by
  have hlt : ∑ i, weightedLoss w d j i < 3 := by
    linarith only [loss_budget hsum hcost,hnear]
  have hj : (∑ i, j i) ≤ 4 := by
    have hle := sum_le_sum (s := univ) fun i _ => loss_floor hw hd i
    rw [← mul_sum] at hle
    by_contra! h
    have h' : (5 : ℝ) ≤ ∑ i, (j i : ℝ) := by exact_mod_cast h
    linarith only [h',hlt,hle]
  refine ⟨hj,fun i => ?_⟩
  have hi : (j i : ℝ) ≤ 4 := by
    exact_mod_cast (single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hj
  have hw' : weightedLoss w d j i < 3 :=
    lt_of_le_of_lt (single_le_sum (f := weightedLoss w d j)
      (fun k _ => le_trans (by positivity) (loss_floor hw hd k)) (mem_univ i)) hlt
  rw [abs_lt]
  constructor
  · by_contra! h
    have hpos : 0 ≤ w i := by linarith only [(hw i).1]
    unfold weightedLoss at hw'
    linarith only [hw',mul_le_mul_of_nonneg_left h hpos,(hw i).1,Nat.cast_nonneg (α := ℝ) (j i)]
  linarith only [hi,hd i]

theorem three_integers {N : ℤ} {x : ℝ} (hl : 2151/1000 ≤ (N : ℝ) - x)
    (hu : (N : ℝ) - x < 515/100) :
    N ∈ Icc ⌊x + 315/100⌋ (⌊x + 315/100⌋ + 2) := by
  have hlo : (⌊x + 315/100⌋ : ℤ) < N + 1 := by
    have h : (⌊x + 315/100⌋ : ℝ) < (N : ℝ) + 1 := by
      linarith only [hl,Int.floor_le (x+315/100)]
    exact_mod_cast h
  have hhi : N < ⌊x + 315/100⌋ + 3 := by
    have h : (N : ℝ) < (⌊x + 315/100⌋ : ℝ) + 3 := by
      linarith only [hu,Int.lt_floor_add_one (x+315/100)]
    exact_mod_cast h
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem offset_bound {n : ℤ} {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hx : |(n : ℝ) - p| < 5) : n ∈ Icc (-4) 5 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hlo : (-5 : ℤ) < n := by
    exact_mod_cast (show (-5 : ℝ) < (n : ℝ) by linarith only [hl,hp.1])
  have hhi : n < (6 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < 6 by linarith only [hu,hp.2])
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem inverse_offset_bound {R : Fin 3 → ℝ} {n : ℤ} {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hd : ∀ i, |d i| < 10)
    (hR : ∑ i, |R i| ≤ 47/100)
    (he : |((n : ℝ) - p) - ∑ i, R i * d i| ≤ 1/10) : n ∈ Icc (-4) 5 := by
  have hsum : |∑ i, R i * d i| ≤ (∑ i, |R i|) * 10 := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i).le (abs_nonneg _)
  apply offset_bound hp
  obtain ⟨hl,hu⟩ := abs_le.mp he
  obtain ⟨hl',hu'⟩ := abs_le.mp hsum
  rw [abs_lt]
  constructor <;> linarith only [hl,hu,hl',hu',hR]

end CoordinateLaws.Optimal
