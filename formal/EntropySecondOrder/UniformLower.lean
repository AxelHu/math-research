import EntropySecondOrder.DeletedPowers
import EntropySecondOrder.LatticeScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A common lower bound at every deletion order

The n perturbations have joint expected number of nonzero inputs
exp(−10). The lower bound is independent of n at each width.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

open Sparse

def ε := exp (-10)

def rate {n : ℕ} (hn : 0 < n) : Set.Ioo (0:ℝ) 1 :=
  ⟨ε/n, div_pos (exp_pos _) (by positivity), by
    have ht : ε < 1 := exp_lt_one_iff.mpr (by norm_num)
    exact (div_lt_one (by positivity : (0:ℝ)<n)).mpr
      (ht.trans_le (by exact_mod_cast hn))⟩

def floorValue := 1 + ε * (20*(1-ε) - 2*π*exp 1)
def lower (u : ℝ) := 1 + ε * (20*(1-ε) - factor ε u)

theorem floor_gt_one : 1 < floorValue := by
  have h₀ : 0 < ε := exp_pos _
  have h₁ : ε ≤ 1/11 := by
    unfold ε
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (show (11:ℝ) ≤ exp 10 by linarith only [add_one_le_exp 10])
  have h₂ : 2*π*exp 1 < 2*3.15*2.7182818286 := by
    gcongr
    · exact pi_lt_d2
    · exact exp_one_lt_d9
  unfold floorValue
  exact lt_add_of_pos_right _ (mul_pos h₀ (by linarith only [h₁,h₂]))

theorem lower_limit : Tendsto lower (𝓝[>] 0) (𝓝 floorValue) :=
  (((factor_limit ε).const_sub (20*(1-ε))).const_mul ε).const_add 1

variable {n : ℕ} {u : ℝ}

theorem rate_identity (hn : 0 < n) : n*(rate hn:ℝ) = ε :=
  mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

theorem uniform_lower (hu : 0 < u) (h₁ : u < 1) (hn : 0 < n) :
    lower u ≤ n*deficit (rate hn) (width u) n := by
  have hs := width_pos hu
  have ht := hit_entropy (rate hn) (r := 10) (rate_identity hn) (by norm_num)
  have he : fullEntropy (rate hn) (width u) n ≤ baseEntropy (width u) + beta (width u)*ε := by
    rw [fullEntropy, full, ← rate_identity hn]
    exact aggregate _ _ hs
  have hh := factor_bound hu h₁ he
  have hl := add_one_le_exp (2*countableEntropy (law (rate hn) n).p (subTotal univ))
  have hd := scaled_deficit (rate hn) hn hs
  rw [rate_identity] at hd
  change 10*(ε*(1-ε)) ≤ _ at ht
  unfold lower
  linarith only [ht,hl,hd,mul_le_mul_of_nonneg_right hh (show 0 ≤ ε from (exp_pos _).le)]

end EntropySecondOrder.Example
