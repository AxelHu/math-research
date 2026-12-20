import DeathKernels.Newton

/-! Row normalization follows from the generator equation and the
absorbing boundary. It is independent of the sign conditions. -/

noncomputable section
namespace DeathKernels

open Finset

def rowMass (K : Kernel) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), K n i

namespace Rates

variable (R : Rates)

theorem mass_step {K : Kernel} (hK : Lower K) (h : Commutes R.gen K) (n : ℕ) :
    rowMass K (n+1) = rowMass K n := by
  let b := fun i => R.x i * K (n+1) i
  have he (j : ℕ) :
      R.x (n+1) * K (n+1) j =
        R.x (n+1) * K n j - (b (j+1) - b j) := by
    have hc := (R.commutes_iff hK).mp h (n+1) j
    rw [Nat.add_sub_cancel] at hc
    dsimp only [b]
    linarith only [hc]
  apply mul_left_cancel₀ (R.pos (Nat.succ_pos n)).ne'
  unfold rowMass
  rw [mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib, sum_range_sub, ← mul_sum, sum_range_succ]
  dsimp only [b]
  rw [R.zero, hK (Nat.lt_succ_self n), hK (Nat.lt_succ_self (n+1))]
  ring

theorem mass {K : Kernel} (hK : Lower K) (h : Commutes R.gen K) (n : ℕ) :
    rowMass K n = K 0 0 := by
  induction n with
  | zero => simp [rowMass]
  | succ n ih => exact (R.mass_step hK h n).trans ih

theorem newton_mass (a : ℕ → ℝ) (n : ℕ) : rowMass (R.newton a) n = a 0 := by
  rw [R.mass (R.newton_lower _) (R.commutes_newton _)]
  exact congrFun (R.newton_diag _) 0

theorem newton_mul (a b : ℕ → ℝ) :
    mul (R.newton a) (R.newton b) = R.newton (a*b) := by
  apply determined_by_diagonal R.lower R.simple ((R.newton_lower b).mul _) (R.newton_lower _)
    ((R.commutes_newton a).mul_right (R.commutes_newton b) R.lower
      (R.newton_lower a) (R.newton_lower b)) (R.commutes_newton _)
  funext n
  rw [diag_mul (R.newton_lower b), newton_diag, newton_diag, newton_diag]
  rfl

theorem product {a b : ℕ → ℝ} (ha : R.CompletelyMonotone a) (hb : R.CompletelyMonotone b) :
    R.CompletelyMonotone (a*b) := by
  apply (R.nonneg_iff _).mp
  intro n i
  rw [← newton_mul]
  exact sum_nonneg fun j _ =>
    mul_nonneg ((R.nonneg_iff _).mpr ha n j) ((R.nonneg_iff _).mpr hb j i)

end Rates
end DeathKernels
