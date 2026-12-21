import CriticalPartners.Bit

/-! Exponential moment of the actual information of an independent finite
array of biased bits. Zero free bits are allowed. -/

noncomputable section

namespace CriticalPartners

open Finset Real

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

def mass (p : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, coin (p i) (x i)

def information (p : ι → ℝ) (x : ι → Bool) : ℝ := -log (mass p x) / log 2

def meanBits (p : ι → ℝ) : ℝ := ∑ i, bits (p i)

theorem mass_pos (hp : ∀ i, FairRange (p i)) (x : ι → Bool) : 0 < mass p x :=
  prod_pos (fun i _ => coin_pos (hp i) _)

theorem mass_total [DecidableEq ι] (p : ι → ℝ) : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => coin (p i) b)]
  simp only [coin_total, prod_const_one]

theorem centered_info (hp : ∀ i, FairRange (p i)) (x : ι → Bool) :
    information p x - meanBits p = ∑ i, fluctuation (p i) (x i) := by
  unfold information mass meanBits fluctuation info
  rw [log_prod (fun i _ => (coin_pos (hp i) (x i)).ne'), sum_sub_distrib]
  simp only [div_eq_mul_inv, ← sum_mul, ← sum_neg_distrib]

theorem independent_exp [DecidableEq ι] (hp : ∀ i, FairRange (p i))
    (a : ℝ) (ha : |a| ≤ 1/2) :
    ∑ x, mass p x * exp (a * (information p x - meanBits p)) ≤
      exp (Fintype.card ι * (4 * a ^ 2)) := by
  calc
    _ = ∏ i, ∑ b, coin (p i) b * exp (a * fluctuation (p i) b) := by
      rw [Fintype.prod_sum (κ := fun _ : ι => Bool)]
      apply sum_congr rfl
      intro x _
      rw [centered_info hp x, mul_sum, exp_sum, prod_mul_distrib]
      rfl
    _ ≤ ∏ _i : ι, exp (4 * a ^ 2) := by
      refine prod_le_prod (fun i _ => ?_) (fun i _ => coin_exp_bound (hp i) ha)
      exact sum_nonneg (fun b _ => mul_nonneg (coin_pos (hp i) b).le (exp_pos _).le)
    _ = _ := by rw [prod_const, card_univ, exp_nat_mul]

/-- The same estimate applies to either one-sided deviation.
The size parameter may majorize the number of actual free bits. -/
theorem one_sided [DecidableEq ι] (hp : ∀ i, FairRange (p i))
    (E : Finset (ι → Bool)) {A a s : ℝ} (hs : |s| = 1)
    (hA : 0 < A) (hcard : (Fintype.card ι : ℝ) ≤ A)
    (ha : 0 < a) (ha' : a ≤ 2 * A)
    (hE : ∀ x ∈ E, a ≤ s * (information p x - meanBits p)) :
    ∑ x ∈ E, mass p x ≤ exp (-(a ^ 2) / (16 * A)) := by
  let r := a / (8 * A)
  have hr : 0 < r := by unfold r; positivity
  have hs' : |r * s| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hr, hs, mul_one]
    unfold r
    rw [div_le_iff₀ (by positivity : 0 < 8 * A)]
    linarith
  have hbound : (∑ x ∈ E, mass p x) * exp (r * a) ≤ exp (A * (4 * r ^ 2)) := by
    calc
      _ ≤ ∑ x ∈ E, mass p x * exp (r * s * (information p x - meanBits p)) := by
        rw [sum_mul]
        refine sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left ?_ (mass_pos hp x).le)
        rw [mul_assoc, exp_le_exp]
        exact mul_le_mul_of_nonneg_left (hE x hx) hr.le
      _ ≤ ∑ x, mass p x * exp (r * s * (information p x - meanBits p)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
          mul_nonneg (mass_pos hp x).le (exp_pos _).le)
      _ ≤ _ := by
        apply (independent_exp hp _ hs').trans
        rw [exp_le_exp, mul_pow, show s ^ 2 = 1 by rw [← sq_abs, hs, one_pow], mul_one]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have he : A * (4 * r ^ 2) = -(a ^ 2) / (16 * A) + r * a := by
    unfold r
    field_simp
    ring
  rw [he, exp_add] at hbound
  exact (mul_le_mul_iff_left₀ (exp_pos _)).mp hbound

end CriticalPartners
