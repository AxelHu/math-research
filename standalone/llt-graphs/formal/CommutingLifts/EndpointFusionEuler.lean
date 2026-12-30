module
public import CommutingLifts.EndpointFusionMarkedSeries

/-!
# Closed inversion of the marking series from the incidence Euler data
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Series

open Differences
variable {K : Type*} [Field K]

theorem normalize {t : K} (ht : Generic t) {r c d i j : ℕ}
    (hc : c ≤ d) (hd : d ≤ r) (le : i ≤ j) (hj : j ≤ min c (r-d)) :
    marks t r c d i j / marks t r c d i i =
      forward (node t r) (link t r c d) i j := by
  induction j, le using Nat.le_induction with
  | base =>
    have hn : marks t r c d i i ≠ 0 := by
      simp only [marks, Nat.sub_self, zero_mul, pow_zero, edge, one_mul]
      exact mul_ne_zero (nonzero ht (by omega)) (nonzero ht (by omega))
    rw [div_self hn]
    simp [forward]
  | succ j le ih =>
    have key := markedStep ht hc le (show j < min c (r-d) by omega)
    have hn : node t r i - node t r (j+1) ≠ 0 := by
      rw [diff _ _ le (by omega)]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht.1) (ht.2 _ (by omega))) (ht.2 _ (by omega))
    rw [forward, prod_Ico_succ_top le, prod_Ico_succ_top (Nat.succ_le_succ le),
        ← div_mul_div_comm]
    change _ = forward (node t r) (link t r c d) i j * _
    rw [← ih (by omega), ← mul_div_assoc, eq_div_iff hn]
    simp only [div_mul_eq_mul_div]
    rw [key]

/-- Recover the desired zero-mark term directly from the Euler data.
One may take a single weight or isotypic coefficient over a rational
function field. The formula includes the cases c=0, d=r and r=0. -/
theorem reconstruct {t : K} (ht : Generic t) {r c d : ℕ}
    (hc : c ≤ d) (hd : d ≤ r) (H L : ℕ → K)
    (input : ∀ i ≤ min c (r-d),
      H i = ∑ j ∈ Ico i (min c (r-d)+1), marks t r c d i j * L j) :
    ∑ i ∈ range (min c (r-d)+1),
      restore (node t r) (link t r c d) i * (H i / marks t r c d i i) = L 0 := by
  apply recover _ _ _ _ (distinct ht hc)
  intro i hi
  rw [input i hi, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hj
  rw [← normalize ht hc hd h₁ (by omega), div_mul_eq_mul_div, div_eq_mul_inv]

end Series

end EndpointFusion

end
end CommutingLifts
