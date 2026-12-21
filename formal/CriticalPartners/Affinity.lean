import CriticalPartners.Product

/-! A finite Hellinger estimate for two arrays of biases. -/

noncomputable section

namespace CriticalPartners

open Finset Real

theorem bit_affinity {p q : ℝ} (hp : FairRange p) (hq : FairRange q) :
    ∑ b, √(coin p b * coin q b) ≤ exp (-(p - q) ^ 2 / 8) := by
  have hp' : 0 ≤ p := by linarith [hp.1]
  have hq' : 0 ≤ q := by linarith [hq.1]
  have hp₁ : p ≤ 1 := by linarith [hp.2]
  have hq₁ : q ≤ 1 := by linarith [hq.2]
  have hs : (√p + √q) ^ 2 ≤ 4 := by
    have h₁ : √p ≤ 1 := by simpa using sqrt_le_sqrt hp₁
    have h₂ : √q ≤ 1 := by simpa using sqrt_le_sqrt hq₁
    nlinarith [sqrt_nonneg p, sqrt_nonneg q]
  have hd : (p - q) ^ 2 ≤ 4 * (√p - √q) ^ 2 := by
    calc
      _ = ((√p + √q) * (√p - √q)) ^ 2 := by
        rw [← sq_sub_sq, sq_sqrt hp', sq_sqrt hq']
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  apply le_trans _ (add_one_le_exp _)
  rw [Fintype.sum_bool]
  simp only [coin, Bool.false_eq_true, ↓reduceIte]
  rw [sqrt_mul hp', sqrt_mul (sub_nonneg.mpr hp₁)]
  nlinarith only [hd, sq_sqrt hp', sq_sqrt hq', sq_sqrt (sub_nonneg.mpr hp₁),
    sq_sqrt (sub_nonneg.mpr hq₁), sq_nonneg (√(1 - p) - √(1 - q))]

def separation {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, (p i - q i) ^ 2

theorem affinity {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    (hp : ∀ i, FairRange (p i)) (hq : ∀ i, FairRange (q i)) :
    ∑ x, √(mass p x * mass q x) ≤ exp (-separation p q / 8) := by
  calc
    _ = ∏ i, ∑ b, √(coin (p i) b * coin (q i) b) := by
      rw [Fintype.prod_sum (κ := fun _ : ι => Bool)]
      apply sum_congr rfl
      intro x _
      unfold mass
      rw [← prod_mul_distrib]
      exact sqrt_prod _ (fun i _ => mul_nonneg (coin_pos (hp i) _).le (coin_pos (hq i) _).le)
    _ ≤ ∏ i, exp (-(p i - q i) ^ 2 / 8) :=
      prod_le_prod (fun i _ => sum_nonneg (fun _ _ => sqrt_nonneg _))
        (fun i _ => bit_affinity (hp i) (hq i))
    _ = _ := by
      rw [← exp_sum, separation]
      simp only [div_eq_mul_inv, ← sum_mul, ← sum_neg_distrib]

end CriticalPartners
