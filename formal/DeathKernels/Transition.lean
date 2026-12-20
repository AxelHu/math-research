import DeathKernels.Stochastic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The pure death transition matrices are defined by the explicit
exponential formula. We verify the backward equation and semigroup. -/

noncomputable section
namespace DeathKernels.Rates

variable (R : Rates)

def multiplier (t : ℝ) (n : ℕ) := Real.exp (-R.x n * t)

def transition (t : ℝ) := R.newton (R.multiplier t)

theorem transition_diag (t : ℝ) (n : ℕ) :
    R.transition t n n = Real.exp (-R.x n * t) :=
  congrFun (R.newton_diag _) n

theorem transition_lower (t : ℝ) : Lower (R.transition t) := R.newton_lower _

theorem transition_commutes (t : ℝ) : Commutes R.gen (R.transition t) :=
  R.commutes_newton _

theorem transition_mass (t : ℝ) (n : ℕ) : rowMass (R.transition t) n = 1 := by
  rw [transition, newton_mass, multiplier, R.zero]
  simp

theorem transition_add (s t : ℝ) :
    R.transition (s+t) = mul (R.transition s) (R.transition t) := by
  have e : R.multiplier (s+t) = R.multiplier s * R.multiplier t := by
    funext i
    simp only [multiplier, mul_add, Real.exp_add, Pi.mul_apply]
  rw [transition, transition, transition, newton_mul, e]

theorem initial_coeff (i d : ℕ) : R.coeff (R.multiplier 0) i (d+1) = 0 := by
  induction d generalizing i with
  | zero => simp [coeff, multiplier]
  | succ d h => rw [coeff, h, h, sub_self, zero_div]

theorem initial (n i : ℕ) : R.transition 0 n i = if n = i then 1 else 0 := by
  rcases lt_trichotomy n i with h | rfl | h
  · rw [R.transition_lower 0 h, if_neg h.ne]
  · simp [transition_diag]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
    rw [if_neg h.ne', show n = i + (d+1) by omega, transition, entry, initial_coeff, mul_zero]

theorem coeff_deriv {a : ℝ → ℕ → ℝ} {b : ℕ → ℝ} {t : ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (b i) t) (i d : ℕ) :
    HasDerivAt (fun s => R.coeff (a s) i d) (R.coeff b i d) t := by
  induction d generalizing i with
  | zero => exact ha i
  | succ d h => exact ((h i).sub (h (i+1))).div_const _

theorem newton_deriv {a : ℝ → ℕ → ℝ} {b : ℕ → ℝ} {t : ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (b i) t) (n i : ℕ) :
    HasDerivAt (fun s => R.newton (a s) n i) (R.newton b n i) t := by
  by_cases h : i ≤ n
  · simp only [newton, if_pos h]
    exact (R.coeff_deriv ha i (n-i)).const_mul _
  · simp only [newton, if_neg h]
    exact hasDerivAt_const t 0

theorem transition_deriv (t : ℝ) (n i : ℕ) :
    HasDerivAt (fun s => R.transition s n i)
      (R.x n * R.transition t (n-1) i - R.x n * R.transition t n i) t := by
  have hm (j : ℕ) : HasDerivAt (fun s => R.multiplier s j)
      ((diag R.gen * R.multiplier t) j) t := by
    simp only [Pi.mul_apply, diag_gen, multiplier]
    simpa only [one_mul, mul_comm] using
      ((hasDerivAt_id' t).const_mul (-R.x j)).exp
  have he : R.newton (diag R.gen) = R.gen :=
    ((R.classification R.lower).mp rfl).symm
  have h := R.newton_deriv hm n i
  rw [← newton_mul, he, R.left] at h
  exact h

end DeathKernels.Rates
