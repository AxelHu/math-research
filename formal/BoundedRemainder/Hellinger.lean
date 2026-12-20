import BoundedRemainder.Entropy

/-!
Square-root coordinates control the entropy of a distribution,
including cells of mass zero. All logarithms are natural.
-/

noncomputable section

namespace BoundedRemainder

open Finset Real

theorem log_mass_half {x : ℝ} (hx : 0 ≤ x) : -x * log x ≤ 1/2 := by
  have h := EntropyTangents.log_support (sqrt_nonneg x) (by norm_num : (0:ℝ) < 1)
  rw [log_one, log_sqrt hx] at h
  have h' := mul_le_mul_of_nonneg_left h (sqrt_nonneg x)
  nlinarith [sq_nonneg (√x - 1/2), sq_sqrt hx,
    congrArg (fun a => a * log x) (sq_sqrt hx)]

theorem entropy_lipschitz_ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) :
    |y^2 * log (y^2) - x^2 * log (x^2)| ≤ 2 * (y-x) := by
  rcases (hx.trans hxy).eq_or_lt with he|hp
  · have hz := le_antisymm (hxy.trans he.ge) hx
    simp [← he, hz]
  have hlog := log_nonpos hp.le hy
  have h₁ : x^2 * log x ≤ x^2 * log y := by
    rcases hx.eq_or_lt with he|hx'
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (log_le_log hx' hxy) (sq_nonneg x)
  have h₂ : 0 ≤ y^2-x^2 := sub_nonneg.mpr ((sq_le_sq₀ hx hp.le).mpr hxy)
  have h₃ := mul_nonpos_of_nonneg_of_nonpos h₂ hlog
  have h₄ := mul_le_mul_of_nonneg_left (EntropyTangents.log_support hx hp) hx
  have h₅ := mul_le_mul_of_nonneg_right (log_mass_half hp.le) (sub_nonneg.mpr hxy)
  have h₆ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (y-x)) hlog
  rw [log_pow, log_pow, abs_le]
  norm_num
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_right (hxy.trans hy) (sub_nonneg.mpr hxy)]

theorem entropy_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |x * log x - y * log y| ≤ 2 * |√x - √y| := by
  rcases le_total (√x) (√y) with h|h
  · have h' := entropy_lipschitz_ordered (sqrt_nonneg x) h (sqrt_le_one.mpr hy')
    rw [sq_sqrt hx, sq_sqrt hy] at h'
    rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact h'
  · have h' := entropy_lipschitz_ordered (sqrt_nonneg y) h (sqrt_le_one.mpr hx')
    rw [sq_sqrt hx, sq_sqrt hy] at h'
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact h'

theorem hellinger_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x*(log x - log y) + y - x := by
  rcases hx.eq_or_lt with he|hx'
  · simp [← he, sq_sqrt hy]
  have hlog := EntropyTangents.log_support (sqrt_nonneg x) (sqrt_pos.mpr (h hx'))
  rw [log_sqrt hx, log_sqrt hy] at hlog
  have h' := mul_le_mul_of_nonneg_left hlog (sqrt_nonneg x)
  linarith [sq_sqrt hx, sq_sqrt hy, congrArg (fun a => a * log x) (sq_sqrt hx),
    congrArg (fun a => a * log y) (sq_sqrt hx)]

variable {ι : Type*} {s : Finset ι} {u v : ι → ℝ}

def H (s : Finset ι) (u : ι → ℝ) := -∑ i ∈ s, u i * log (u i)
def KL (s : Finset ι) (u v : ι → ℝ) := ∑ i ∈ s, u i * (log (u i) - log (v i))

theorem hellinger_kl (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hac : ∀ i ∈ s, 0 < u i → 0 < v i) (h₁ : ∑ i ∈ s, u i = 1)
    (h₂ : ∑ i ∈ s, v i = 1) :
    ∑ i ∈ s, (√(u i) - √(v i))^2 ≤ KL s u v := by
  have h := sum_le_sum fun i hi => hellinger_cell (hu i hi) (hv i hi) (hac i hi)
  rw [sum_sub_distrib, sum_add_distrib, h₁, h₂, add_sub_cancel_right] at h
  exact h

theorem entropy_kl (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hac : ∀ i ∈ s, 0 < u i → 0 < v i) (h₁ : ∑ i ∈ s, u i = 1)
    (h₂ : ∑ i ∈ s, v i = 1) :
    (H s u - H s v)^2 ≤ 4 * s.card * KL s u v := by
  have h₀ : |H s u - H s v| ≤ 2 * ∑ i ∈ s, |√(u i) - √(v i)| := by
    rw [H, H, neg_sub_neg, abs_sub_comm, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    exact entropy_lipschitz (hu i hi) ((single_le_sum hu hi).trans_eq h₁)
      (hv i hi) ((single_le_sum hv hi).trans_eq h₂)
  have h := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h₀)).mpr h₀
  rw [sq_abs, mul_pow] at h
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |√(u i) - √(v i)|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hkl := mul_le_mul_of_nonneg_left (hellinger_kl hu hv hac h₁ h₂)
    (Nat.cast_nonneg (α := ℝ) s.card)
  linarith

end BoundedRemainder
