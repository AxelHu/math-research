import SparseReturns.Projection

/-!
# The binomial projection and its tolerance
-/

open Finset TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

def coeff (h i : ℕ) : ℤ := (-1)^(i+h) * h.choose i

def diff (h : ℕ) (i : Fin (h+1)) : ℤ := coeff h i

theorem diff_weight (h : ℕ) : weight (diff h) = 2^h := by
  simp only [weight, diff, coeff, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, Nat.abs_cast]
  rw [Fin.sum_univ_eq_sum_range (fun i => (h.choose i : ℝ))]
  exact_mod_cast Nat.sum_range_choose h

theorem project_diff (h : ℕ) (g a x : ℝ) :
    project (diff h) (fun s => a*g^s.val*x) = a*((g-1)^h*x) := by
  unfold project diff
  rw [Fin.sum_univ_eq_sum_range (fun i => (coeff h i : ℝ)*(a*g^i*x))]
  rw [sub_pow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coeff
  push_cast
  ring

theorem decode_diff {h m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    {δ g a b x y : ℝ}
    (ha : IntegralReal (m*(a*((g-1)^h*y))))
    (hb : IntegralReal (m*(b*((g-1)^h*y))))
    (hs : ∀ i : Fin (h+1), |a*g^i.val*x-a*g^i.val*y| ≤ δ)
    (hs' : ∀ i : Fin (h+1), |b*g^i.val*x-b*g^i.val*y| ≤ δ)
    (hc : ∀ i : Fin (h+1), cell L (a*g^i.val*x) = cell L (b*g^i.val*x))
    (ht : m * ((2:ℝ)^h * (2*δ+1/L)) < 1) :
    Int.fract (a*((g-1)^h*y)) = Int.fract (b*((g-1)^h*y)) := by
  rw [← project_diff] at ha hb
  rw [← project_diff, ← project_diff]
  rw [← diff_weight] at ht
  exact decode_projection hm hL ha hb hs hs' hc ht

end
end SparseReturns
