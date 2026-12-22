import EntropyIncrements.Countable.Product
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Gaussian on the integer lattice

We use the width s = sqrt(2π) σ. Monotone sum-integral comparisons give
a partition function within one unit of s, with no asymptotic input.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

def beta (s : ℝ) := π/s^2

def kernel (s : ℝ) (k : ℤ) := exp (-beta s * (k:ℝ)^2)

def partition (s : ℝ) := ∑' k, kernel s k

def lattice (s : ℝ) (k : ℤ) := kernel s k / partition s

variable {s : ℝ}

theorem beta_pos (hs : 0 < s) : 0 < beta s := by unfold beta; positivity

private theorem kernel_nat (hs : 0 < s) : Summable (fun n : ℕ => kernel s n) := by
  have hb := beta_pos hs
  have h₁ : exp (-beta s) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  refine Summable.of_nonneg_of_le (fun n => (exp_pos _).le) ?_
    (summable_geometric_of_lt_one (exp_pos _).le h₁)
  intro n
  rw [kernel,← exp_nat_mul,Int.cast_natCast,exp_le_exp]
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  rw [mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hb.le)

theorem kernel_sum (hs : 0 < s) :
    HasSum (kernel s) (2*(∑' n : ℕ, kernel s n)-1) := by
  have h := (kernel_nat hs).hasSum
  have g : HasSum (fun n : ℕ => kernel s (-(n:ℤ))) (∑' n : ℕ, kernel s n) := by
    simpa only [kernel,Int.cast_neg,neg_sq] using h
  simpa only [kernel,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,two_mul]
    using (HasSum.of_nat_of_neg (f := kernel s) h g)

theorem kernel_summable (hs : 0 < s) : Summable (kernel s) := (kernel_sum hs).summable

theorem partition_pos (hs : 0 < s) : 0 < partition s :=
  (kernel_summable hs).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem lattice_pos (hs : 0 < s) (k : ℤ) : 0 < lattice s k :=
  div_pos (exp_pos _) (partition_pos hs)

theorem lattice_total (hs : 0 < s) : HasSum (lattice s) 1 := by
  have h := (kernel_summable hs).hasSum.div_const (partition s)
  change HasSum (lattice s) (partition s / partition s) at h
  rwa [div_self (partition_pos hs).ne'] at h

theorem partition_bounds (hs : 0 < s) : s-1 ≤ partition s ∧ partition s ≤ s+1 := by
  let g := fun x : ℝ => exp (-beta s * x^2)
  let p := fun n : ℕ => kernel s n
  have hb := beta_pos hs
  have hi := intervalIntegral_tendsto_integral_Ioi 0
    (integrable_exp_neg_mul_sq hb).integrableOn tendsto_natCast_atTop_atTop
  have hroot : √(π/beta s) = s := by
    have he : π/beta s = s^2 := by unfold beta; field_simp
    rw [he,sqrt_sq hs.le]
  rw [integral_gaussian_Ioi,hroot] at hi
  have hdec (n : ℕ) : AntitoneOn g (Set.Icc 0 (0+(n:ℝ))) := by
    intro x hx y _ hxy
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hx.1 hxy 2) (neg_nonpos.mpr hb.le))
  have ht : HasSum p (∑' n, p n) := (kernel_nat hs).hasSum
  have hu := (hasSum_nat_add_iff' (f := p) 1).mpr ht
  have h₁ : s/2 ≤ ∑' n, p n := by
    refine le_of_tendsto_of_tendsto' hi ht.tendsto_sum_nat fun n => ?_
    simpa only [zero_add,p,kernel,Int.cast_natCast,g] using (hdec n).integral_le_sum
  have h₂ : (∑' n, p n) - ∑ i ∈ range 1, p i ≤ s/2 := by
    refine le_of_tendsto_of_tendsto' hu.tendsto_sum_nat hi fun n => ?_
    simpa only [zero_add,p,kernel,Int.cast_natCast,g] using (hdec n).sum_le_integral
  rw [sum_range_one,show p 0 = 1 by simp [p,kernel]] at h₂
  rw [partition,(kernel_sum hs).tsum_eq]
  change s-1 ≤ 2*(∑' n, p n)-1 ∧ 2*(∑' n, p n)-1 ≤ s+1
  constructor <;> linarith only [h₁,h₂]

end EntropySecondOrder.Example
