import SmoothImages.Rows

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {Ω : Type*} [Fintype Ω] [DecidableEq ι] {p : Ω → ℝ} {n : ℕ} {A L R : ℝ}

omit [Fintype ι] in
theorem mass_floor (hp : ∀ b, 0 < p b) (ha : ∀ b, exp (-A) ≤ p b)
    (S : (Fin n → Ω) → ι) (hS : Function.Surjective S) (i : ι) :
    exp (-(↑n * A)) ≤ masses (productWeight p n) S i := by
  obtain ⟨x, hx⟩ := hS i
  have hw : exp (-(↑n * A)) ≤ productWeight p n x := by
    calc
      _ = ∏ _j : Fin n, exp (-A) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul, mul_neg]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => (exp_pos _).le) (fun j _ => ha (x j))
  unfold masses piece av
  refine hw.trans ?_
  have hle := Finset.single_le_sum
    (f := fun y => productWeight p n y * (if S y = i then (1 : ℝ) else 0))
    (fun y _ => mul_nonneg (productWeight_pos hp n y).le (by split <;> simp))
    (Finset.mem_univ x)
  simpa only [hx, if_true, mul_one] using hle

omit [DecidableEq ι] in
theorem centered_bound {m : ι → ℝ} {a : ℝ} (hs : ∑ i, m i = 1)
    (ha : ∀ i, exp (-a) ≤ m i) (i : ι) : |centered m i| ≤ a := by
  have hm : ∀ i, 0 < m i := fun j => (exp_pos _).trans_le (ha j)
  have hu (j : ι) : -log (m j) ≤ a := by
    have h := log_le_log (exp_pos _) (ha j)
    rw [log_exp] at h
    linarith
  have hl (j : ι) : 0 ≤ -log (m j) := by
    have hj : m j ≤ ∑ i, m i := Finset.single_le_sum (fun k _ => (hm k).le) (Finset.mem_univ j)
    exact neg_nonneg.mpr (log_nonpos (hm j).le (hj.trans_eq hs))
  have hav : av m (fun j => -log (m j)) = entropy m := by
    simp only [av, entropy, mul_neg, Finset.sum_neg_distrib]
  have h₁ : 0 ≤ entropy m := by
    rw [← hav, ← av_const hs (0 : ℝ)]
    exact av_le hm hl
  have h₂ : entropy m ≤ a := by
    rw [← hav, ← av_const hs a]
    exact av_le hm hu
  rw [centered, abs_le]
  constructor <;> linarith [hl i, hu i]

/-- Concentration of the information of an arbitrary label of a finite product,
from the power sums of its one-coordinate transition rows. -/
theorem product_concentration (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1)
    (ha : ∀ b, exp (-A) ≤ p b) (S : (Fin n → Ω) → ι) (hS : Function.Surjective S)
    (hL : 0 < L) (hR : 0 ≤ R) (hr : ∀ k i, rowPower p S (1 - 2 * L) k i ≤ R) :
    Concentrated (masses (productWeight p n) S)
      (↑n * max (4 / L ^ 2 * R) (A / L)) := by
  have hf := mass_floor hp ha S hS
  have hm := fun i => (exp_pos _).trans_le (hf i)
  have hn : (0 : ℝ) ≤ ↑n := Nat.cast_nonneg n
  apply rows_concentrated hp hs S hm hL hr
  · exact mul_nonneg hn ((mul_nonneg (by positivity) hR).trans (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hn
  intro i
  have h₁ := centered_bound (masses_sum (productWeight_sum hs n) S) hf i
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp (le_max_right _ _)) hn)

end SmoothImages
