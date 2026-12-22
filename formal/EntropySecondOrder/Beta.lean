import EntropySecondOrder.Median
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mean of the first-mode splitting coefficient

The antiderivative below avoids the change of variables at the
endpoint corresponding to infinite observation time.
-/

noncomputable section
open Filter Real Set
open scoped Topology

namespace EntropySecondOrder

open MeasureTheory

def share (k : ℕ) (u : ℝ) := ((k:ℝ)+1) * exp (-2*u) * (1-exp (-2*u))^k

def cumulative (k : ℕ) (u : ℝ) :=
  (1-exp (-2*u))^(k+1) - ((k:ℝ)+1) / (k+2) * (1-exp (-2*u))^(k+2)

theorem share_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ kernel u * share k u := by
  have h : 0 ≤ 1-exp (-2*u) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hu]))
  unfold kernel share
  positivity

theorem cumulative_deriv (k : ℕ) (u : ℝ) :
    HasDerivAt (cumulative k) (kernel u * share k u) u := by
  have h : HasDerivAt (fun u : ℝ => 1-exp (-2*u)) (2*exp (-2*u)) u := by
    convert (((hasDerivAt_id' u).const_mul (-2)).exp).const_sub 1 using 1
    ring
  convert (h.fun_pow (k+1)).sub ((h.fun_pow (k+2)).const_mul (((k:ℝ)+1) / (k+2))) using 1
  simp only [Nat.succ_sub_one,show k+2-1 = k+1 by omega,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,kernel,share,pow_succ]
  field_simp
  ring

theorem cumulative_limit (k : ℕ) : Tendsto (cumulative k) atTop (𝓝 (1/((k:ℝ)+2))) := by
  have hu : Tendsto (fun u : ℝ => 2*u) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h : Tendsto (fun u : ℝ => 1-exp (-2*u)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,neg_mul,sub_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_sub 1
  have he := (h.pow (k+1)).sub ((h.pow (k+2)).const_mul (((k:ℝ)+1) / (k+2)))
  simp only [one_pow,mul_one] at he
  convert he using 2
  field_simp
  ring

theorem share_int (k : ℕ) : Integrable (fun u => kernel u * share k u) halfLine :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => cumulative_deriv k u)
    (fun _ hu => share_nonneg k (le_of_lt hu)) (cumulative_limit k)

theorem share_integral (k : ℕ) :
    ∫ u, kernel u * share k u ∂halfLine = 1/((k:ℝ)+2) := by
  change (∫ u in Ioi (0:ℝ), kernel u * share k u) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => cumulative_deriv k u)
    (share_int k) (cumulative_limit k)]
  simp [cumulative]

end EntropySecondOrder
