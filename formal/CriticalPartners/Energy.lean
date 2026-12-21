import CriticalPartners.Certificate

/-! The exact critical cancellation for the sum over parent cells. -/

noncomputable section

namespace CriticalPartners

open Finset Real

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- The ratio estimate uses the original parent, even if the observation is restricted. -/
theorem energy_bound {m b h : α → ℝ} {B r : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i, m i ≤ 1)
    (hb' : ∀ i, b i ≤ m i)
    (hh : ∀ i, 0 ≤ h i) (hh' : ∀ i, h i ≤ B * (m i * (2 : ℝ) ^ (-r))) :
    ∑ i, √(b i * h i) ≤ √B * (2 : ℝ) ^ (-r / 2) := by
  have ht : (0 : ℝ) ≤ 2 := by norm_num
  have hs : ((2 : ℝ) ^ (-r / 2)) ^ 2 = 2 ^ (-r) := by
    rw [← rpow_mul_natCast ht]
    norm_num
  calc
    _ ≤ ∑ i, m i * (√B * (2 : ℝ) ^ (-r / 2)) := by
      apply sum_le_sum
      intro i _
      have hbound := mul_le_mul (hb' i) (hh' i) (hh i) (hm i)
      apply (sqrt_le_sqrt hbound).trans
      have he : m i * (B * (m i * (2 : ℝ) ^ (-r))) =
          (m i * (√B * (2 : ℝ) ^ (-r / 2))) ^ 2 := by
        rw [mul_pow, mul_pow, hs, sq_sqrt hB]
        ring
      rw [he, sqrt_sq (mul_nonneg (hm i) (by positivity))]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hM

theorem cancel_window {m b h : α → ℝ} {B R a : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i, m i ≤ 1)
    (hb' : ∀ i, b i ≤ m i)
    (hh : ∀ i, 0 ≤ h i) (hh' : ∀ i, h i ≤ B * (m i * (2 : ℝ) ^ (-(R + a)))) :
    (2 : ℝ) ^ (R / 2) * ∑ i, √(b i * h i) ≤ √B * (2 : ℝ) ^ (-a / 2) := by
  apply (mul_le_mul_of_nonneg_left (energy_bound hB hm hM hb' hh hh') (by positivity :
    0 ≤ (2 : ℝ) ^ (R / 2))).trans
  rw [mul_left_comm, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact le_of_eq (by rw [show R / 2 + -(R + a) / 2 = -a / 2 by ring])

/-- The two outputs of the certificate are combined over all parents. -/
theorem retained_energy {p : ι → ℝ} {R a A B : ℝ}
    (hc : LightCertificate p (R + a) a A) (hB : 0 ≤ B)
    {m b : α → ℝ} (hm : ∀ i, 0 ≤ m i) (hM : ∑ i, m i ≤ 1)
    (hb' : ∀ i, b i ≤ m i)
    {η : α → (ι → Bool) → ℝ} (hη : ∀ i x, 0 ≤ η i x)
    (hη' : ∀ i x, η i x ≤ m i * mass p x)
    (S : α → Finset (ι → Bool)) (hS : ∀ i, S i ⊆ light p (R + a))
    (hN : ∀ i, ((S i).card : ℝ) ≤ B) :
    (∑ i, ∑ x ∈ heavy p (R + a), η i x) ≤ exp (-(a ^ 2) / (16 * A)) ∧
    (2 : ℝ) ^ (R / 2) * ∑ i, √(b i * ∑ x ∈ S i, η i x) ≤ √B * (2 : ℝ) ^ (-a / 2) := by
  have hcert (i : α) := hc (m i) (η i) (hm i) (hη' i)
  constructor
  · apply (sum_le_sum (s := univ) (fun i _ => (hcert i).1)).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (exp_pos _).le hM
  · exact cancel_window hB hm hM hb' (fun i => sum_nonneg (fun x _ => hη i x))
      (fun i => (hcert i).2 (S i) B (hS i) (hN i))

/-- In the cover direction the critical powers cancel exactly. -/
theorem cover_cost {p : ι → ℝ} {S R a A g : ℝ} (hc : CoverCertificate p (R - a) a A)
    {L : ℝ} (hL : L ≤ (2 : ℝ) ^ (S + g)) :
    L * ((heavy p (R - a)).card : ℝ) * (2 : ℝ) ^ (-(S + R)) ≤ (2 : ℝ) ^ (g - a) := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hL hc.1 (Nat.cast_nonneg _)
    (by positivity)) (by positivity : 0 ≤ (2 : ℝ) ^ (-(S + R)))).trans
  rw [← rpow_add (by norm_num : (0 : ℝ) < 2), ← rpow_add (by norm_num : (0 : ℝ) < 2),
    show S + g + (R - a) + -(S + R) = g - a by ring]

end CriticalPartners
