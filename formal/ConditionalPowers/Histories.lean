import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Information bookkeeping at a prescribed final cell.
Step classes are marked, normal, or supplementary. Only the last
two pay for a projected label.
-/
namespace ConditionalPowers
open Finset Real
variable {ι : Type*} [Fintype ι]

/-- Each of three classes costs at most C after multiplying by the
exponential of the charged information. The classification may depend
on the whole past. -/
theorem three_charges (p : ι → ℝ) (cl : ι → Fin 3) (price : Fin 3 → ℝ)
    {C : ℝ} (h : ∀ u, (∑ i with cl i = u, p i) ≤ C * exp (-price u)) :
    ∑ i, p i * exp (price (cl i)) ≤ 3*C := by
  classical
  calc
    _ = ∑ u : Fin 3, (∑ i with cl i = u, p i) * exp (price u) := by
      simp only [sum_mul, sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp
    _ ≤ ∑ _u : Fin 3, C := by
      refine sum_le_sum fun u _ => ?_
      calc
        _ ≤ C * exp (-price u) * exp (price u) :=
          mul_le_mul_of_nonneg_right (h u) (exp_pos _).le
        _ = _ := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = _ := by simp

/-- A predictable cumulative charge across the finite list of
levels.  Nonnegative weights may already exclude unreachable paths. -/
theorem path_information (p z : ℕ → ι → ℝ)
    (K : ℕ → ι → ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ n i, 0 ≤ p n i)
    (h0 : ∑ i, p 0 i * exp (z 0 i) ≤ 1)
    (hnext : ∀ n j, p (n+1) j = ∑ i, p n i * K n i j)
    (hcost : ∀ n i, ∑ j, K n i j * exp (z (n+1) j - z n i) ≤ B) (n : ℕ) :
    ∑ i, p n i * exp (z n i) ≤ B^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    simp_rw [hnext n, sum_mul]
    rw [sum_comm, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hB)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcost n i) (mul_nonneg (hp n i) (exp_pos _).le))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [show ∀ x y z w : ℝ, x*y*(z*w) = x*z*(y*w) from by intros;ring,
      ← exp_add, add_sub_cancel]

theorem filtered_paths (p z : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S : Finset ι) {a B : ℝ} (hs : ∀ i ∈ S, a ≤ z i)
    (hc : ∑ i, p i * exp (z i) ≤ B) : ∑ i ∈ S, p i ≤ B * exp (-a) := by
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos a), sum_mul]
  calc
    _ ≤ ∑ i ∈ S, p i * exp (z i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hs i hi)) (hp i)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (hp i) (exp_pos _).le)).trans hc

/-- The supplementary gain pays for missed charges, projected cap
loss and all possible final cells. -/
theorem counting_margin {k d r ζ τ a t : ℝ}
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hr' : r ≤ ζ*d/8) (ht' : k*τ ≤ ζ*d/8)
    (ha : ζ ≤ a) (ht : t ≤ τ) (ht0 : 0 ≤ t) (ha0 : 0 ≤ a) :
    k + 3*ζ*d/4 ≤ (1-t-a)*(k-r) + a*(k+d) := by
  nlinarith [mul_le_mul_of_nonneg_right ha hd,
    mul_le_mul_of_nonneg_left ht hk, mul_nonneg ht0 hr,
    mul_nonneg ha0 hr]

end ConditionalPowers
