import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
An algebraic version of the complex phase lift for Q = 2P + 1.
At a lattice site z denotes the signed h-th root of the phase.
The center E can be either 1 or -1.
-/

noncomputable section

namespace OptimalGrids

open Complex

theorem unit_nonzero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro e
  simp [e] at hz

theorem heat_defect {z E : ℂ} (hz : ‖z‖ = 1) (he : E^2 = 1) (P : ℕ) :
    ‖2 * E * (z^P)⁻¹ - z - (z^(2*P+1))⁻¹‖ = ‖z^(P+1) - E‖^2 := by
  have h₁ := pow_ne_zero P (unit_nonzero hz)
  have h₂ := pow_ne_zero (2*P+1) (unit_nonzero hz)
  have h₃ : (z^P)⁻¹ * z^(2*P+1) = z^(P+1) := by
    rw [show 2*P+1 = P+(P+1) by omega, pow_add z P (P+1), ← mul_assoc,
      inv_mul_cancel₀ h₁, one_mul]
  have hid : (2 * E * (z^P)⁻¹ - z - (z^(2*P+1))⁻¹) * z^(2*P+1) =
      -(z^(P+1) - E)^2 := by
    rw [sub_mul, sub_mul, inv_mul_cancel₀ h₂, mul_assoc, h₃]
    have hpow : z * z^(2*P+1) = (z^(P+1))^2 := by
      rw [← pow_mul, show (P+1)*2 = 2*P+1+1 by omega, ← pow_succ']
    rw [hpow]
    linear_combination he
  have ht := congrArg norm hid
  simpa only [norm_mul, norm_neg, norm_pow, hz, one_pow, mul_one] using ht

theorem second_difference {z : ℂ} (hz : ‖z‖ = 1) (P : ℕ) :
    let Q := 2*P+1
    let A := z^(P+1)
    ‖z^(Q*Q) - 2 * (z^Q)⁻¹ + z‖ = ‖(A^Q)^2 + A^2 - 2‖ := by
  let Q := 2*P+1
  let A := z^(P+1)
  have he : z^(Q+1) = A^2 := by
    unfold A
    rw [← pow_mul, show (P+1)*2 = Q+1 by unfold Q; omega]
  have h₁ : z^(Q*Q)*z^Q = (A^Q)^2 := by
    rw [← pow_add, show Q*Q+Q=(Q+1)*Q by ring, pow_mul z (Q+1) Q,
      he, ← pow_mul A 2 Q, ← pow_mul A Q 2, Nat.mul_comm 2 Q]
  have h₂ : z * z^Q = A^2 := by rw [← pow_succ', he]
  have hid : (z^(Q*Q) - 2 * (z^Q)⁻¹ + z)*z^Q = (A^Q)^2+A^2-2 := by
    rw [add_mul, sub_mul, h₁, h₂, mul_assoc, inv_mul_cancel₀
      (pow_ne_zero Q (unit_nonzero hz))]
    ring
  have ht := congrArg norm hid
  simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using ht

theorem square_error {A E : ℂ} (hA : ‖A‖ = 1) (hE : ‖E‖ = 1) (he : E^2 = 1) :
    ‖A^2-1‖ ≤ 2*‖A-E‖ := by
  have h : A^2-1 = (A+E)*(A-E) := by rw [← he]; ring
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by rw [hA, hE]; norm_num))
    (norm_nonneg _)

theorem fourth_error {M : ℂ} (hM : ‖M‖ = 1) :
    4 * ‖M-1‖ ≤ ‖M^4-1‖ + 6 * ‖M-1‖^2 := by
  have h : (4:ℂ)*(M-1) = (M^4-1)-(M^2+2*M+3)*(M-1)^2 := by ring
  have hb : ‖M^2 + 2*M + 3‖ ≤ 6 := by
    have h₂ : ‖(2:ℂ)‖ = 2 := by norm_num
    have h₃ : ‖(3:ℂ)‖ = 3 := by norm_num
    refine (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _ |>.trans ?_)
    rw [norm_mul, norm_pow, hM, h₂, h₃]
    norm_num
  have h₄ : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [← h₄, ← norm_mul, h]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem recover_product {A B M X E : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hX : ‖X‖ = 1) (hE : ‖E‖ = 1)
    (he : E^2 = 1) (hm : M = A*X) (hid : M^4=A^2*B^2) :
    4 * ‖M-1‖ ≤ ‖B^2+A^2-2‖ + 14 * (‖A-E‖^2 + ‖X-E‖^2 + ‖B-E‖^2) := by
  have hM : ‖M‖ = 1 := by rw [hm, norm_mul, hA, hX, one_mul]
  have h₁ : ‖M-1‖ ≤ ‖A-E‖ + ‖X-E‖ := by
    have hh : M-1 = (A-E)*X+E*(X-E) := by rw [hm]; linear_combination he
    rw [hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hX, hE, mul_one, one_mul]
  have h₂ : ‖M^4 - 1‖ ≤ ‖B^2 + A^2 - 2‖ + (2 * ‖A-E‖) * (2 * ‖B-E‖) := by
    rw [show M^4-1=(B^2+A^2-2)+(A^2-1)*(B^2-1) by rw [hid]; ring]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    exact mul_le_mul (square_error hA hE he) (square_error hB hE he)
      (norm_nonneg _) (by positivity)
  have h₃ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₁
  linarith [fourth_error hM, sq_nonneg (‖A-E‖-‖B-E‖),
    sq_nonneg (‖A-E‖-‖X-E‖), sq_nonneg ‖X-E‖, sq_nonneg ‖B-E‖]

/-- Pointwise recovery of the division-point distance, with the
distance on the unit circle measured by its chord. -/
theorem phase_recovery {z E : ℂ} (hz : ‖z‖ = 1) (hE : ‖E‖ = 1)
    (he : E^2 = 1) (P : ℕ) :
    let Q := 2*P+1
    let h := P+1
    let A := z^h
    4 * ‖A^h-1‖ ≤ ‖z^(Q*Q) - 2*(z^Q)⁻¹ + z‖ +
      14 * (‖A-E‖^2 + ‖A^P-E‖^2 + ‖A^Q-E‖^2) := by
  let Q := 2*P+1
  let h := P+1
  let A := z^h
  have hA : ‖A‖ = 1 := by rw [show A=z^h by rfl, norm_pow, hz, one_pow]
  have hid : (A^h)^4=A^2*(A^Q)^2 := by
    rw [← pow_mul A h 4, ← pow_mul A Q 2, ← pow_add]
    congr 1
    unfold Q h
    omega
  have hf := recover_product hA (by rw [norm_pow, hA, one_pow] : ‖A^Q‖=1)
    (by rw [norm_pow, hA, one_pow] : ‖A^P‖=1) hE he (pow_succ' A P) hid
  have hs := second_difference hz P
  change 4 * ‖A^h-1‖ ≤ ‖z^(Q*Q)-2*(z^Q)⁻¹+z‖ + _
  rw [hs]
  exact hf

end OptimalGrids
