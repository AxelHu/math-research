import EntropySecondOrder.Hermite
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Orthogonality from the real three-term recurrence
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal
open Polynomial

def pairing (m n : ℕ) := moment (he m * he n) 0

theorem pairing_step (m n : ℕ) :
    pairing (m+1) n = pairing m (n+1) + n * pairing m (n-1) - m * pairing (m-1) n := by
  have hx : he (m+1) * he n =
      (he m * he (n+1) + C (n:ℝ) * (he m * he (n-1))) -
      C (m:ℝ) * (he (m-1) * he n) := by
    rw [he_step m,he_step n]
    ring
  rw [pairing,hx,moment_sub,moment_add,moment_scale,moment_scale]
  rfl

theorem pairing_lt {m n : ℕ} (hm : m < n) : pairing m n = 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases m with
    | zero =>
      rw [pairing,he_zero,one_mul,moment_zero,he_mean,if_neg (by omega)]
    | succ m =>
      rw [pairing_step,ih m (by omega) (show m < n+1 by omega),
        ih m (by omega) (show m < n-1 by omega),
        ih (m-1) (by omega) (show m-1 < n by omega)]
      ring

theorem pairing_diag (m : ℕ) : pairing m m = m.factorial := by
  induction m with
  | zero =>
    rw [pairing,he_zero,one_mul,moment_zero]
    simp
  | succ m ih =>
    rw [pairing_step,pairing_lt (show m < m+1+1 by omega),Nat.succ_sub_one,ih,
      pairing_lt (show m-1 < m+1 by omega),Nat.factorial_succ]
    push_cast
    ring

theorem pairing_eq (m n : ℕ) :
    pairing m n = if m=n then (m.factorial:ℝ) else 0 := by
  rcases lt_trichotomy m n with h|h|h
  · rw [pairing_lt h,if_neg h.ne]
  · subst n
    rw [pairing_diag,if_pos rfl]
  · rw [show pairing m n = pairing n m by unfold pairing;rw [mul_comm],
      pairing_lt h,if_neg h.ne']

theorem mode_inner (m n : ℕ) :
    ⟪mode m,mode n⟫ = if m=n then (1:ℝ) else 0 := by
  rw [mode,mode,inner_toLp]
  have hu : poly m * poly n = C (size m)⁻¹ * (C (size n)⁻¹ * (he m * he n)) := by
    unfold poly
    ring
  have h : (∫ x : ℝ, (poly m).eval (-x) * (poly n).eval (-x) ∂std) =
      moment (poly m * poly n) 0 := by
    rw [moment_zero]
    apply integral_congr_ae
    filter_upwards with x
    rw [eval_mul]
  rw [h,hu,moment_scale,moment_scale,← pairing,pairing_eq]
  split
  · subst n
    rw [← size_sq m]
    have hm := size_pos m
    field_simp
  · ring

theorem orthonormal : Orthonormal ℝ mode :=
  orthonormal_iff_ite.mpr mode_inner

theorem mode_zero : mode 0 = vec 0 := by
  apply Lp.ext
  exact (mode_ae 0).trans (by simpa using (vec_ae 0).symm)

theorem mode_one : mode 1 = -xVec := by
  apply Lp.ext
  filter_upwards [mode_ae 1, Lp.coeFn_neg xVec, std_mem.coeFn_toLp] with x hx hn he
  rw [hx,hn,poly_one,eval_X]
  exact congrArg Neg.neg he.symm

end Normal
end EntropySecondOrder
