module
public import CommutingLifts.BicumulantsWeight

/-!
# Newton interpolation without distinctness assumptions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Newton

variable {R : Type*} [CommRing R] (x : ℕ → R)

/-- Value at x n of the monic Newton polynomial of degree k. -/
def basis (k n : ℕ) := ∏ i ∈ range k, (x n - x i)

theorem vanishes {k n} (h : n < k) : basis x k n = 0 :=
  prod_eq_zero (mem_range.mpr h) (sub_self _)

theorem raise (k n : ℕ) : basis x (k+1) n + x k * basis x k n = x n * basis x k n := by
  rw [basis,prod_range_succ,basis]
  ring

/-- The expansion for the m-th power. -/
def coeff : ℕ → ℕ → R
  | 0,k => if k = 0 then 1 else 0
  | m+1,0 => x 0 * coeff m 0
  | m+1,k+1 => coeff m k + x (k+1) * coeff m (k+1)

theorem above {m k} (h : m < k) : coeff x m k = 0 := by
  induction m generalizing k with
  | zero => rw [coeff,ite_eq_right (by omega)]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k => rw [coeff,ih (by omega),ih (by omega),mul_zero,zero_add]

@[simp] theorem top_coeff (m) : coeff x m m = 1 := by
  induction m with
  | zero => simp [coeff]
  | succ m ih => rw [coeff,ih,above _ (Nat.lt_succ_self m),mul_zero,add_zero]

theorem predecessor (m n : ℕ) :
    (∑ k ∈ range (n+1), coeff x (m+1) k * basis x k n) =
      (∑ k ∈ range (n+1), coeff x m k * basis x (k+1) n) +
        ∑ k ∈ range (n+1), x k * coeff x m k * basis x k n := by
  conv_lhs =>
    rw [sum_range_succ']
  conv_rhs =>
    lhs
    rw [sum_range_succ]
  conv_rhs =>
    rhs
    rw [sum_range_succ']
  simp only [coeff,vanishes x (Nat.lt_succ_self n),mul_zero,add_zero,add_mul,
    sum_add_distrib,add_assoc]

theorem expansion (m n : ℕ) :
    (∑ k ∈ range (n+1), coeff x m k * basis x k n) = x n ^ m := by
  induction m with
  | zero => simp [coeff,basis]
  | succ m ih =>
    rw [predecessor,← sum_add_distrib,pow_succ',← ih,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    calc
      _ = coeff x m k * (basis x (k+1) n + x k * basis x k n) := by ring
      _ = _ := by rw [raise]; ring

end Newton

end Bicumulants

end
end CommutingLifts
