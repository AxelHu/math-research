module
public import CommutingLifts.CumulantsSeries

/-!
# Clearing (q-1)^s coefficientwise and returning to integer polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Series
open Degree Finset Polynomial
open scoped Classical

variable {s a d : ℕ}

abbrev Seq := ℕ → ℤ

def shift : Seq →ₗ[ℤ] Seq where
  toFun x n := Nat.casesOn n 0 x
  map_add' _ _ := by funext n; cases n <;> simp
  map_smul' _ _ := by funext n; cases n <;> simp

def step : Seq →ₗ[ℤ] Seq := shift - 1

def clear : ℕ → Seq →ₗ[ℤ] Seq
  | 0 => 1
  | n+1 => (clear n).comp step

def coeffs : ℤ[X] →ₗ[ℤ] Seq where
  toFun p := p.coeff
  map_add' f g := funext (coeff_add f g)
  map_smul' a f := by
    funext d
    change (a • f).coeff d = a * f.coeff d
    rw [Polynomial.smul_eq_C_mul,coeff_C_mul]

theorem one_step (p : ℤ[X]) : coeffs ((X - 1) * p) = step (coeffs p) := by
  funext n
  rw [sub_mul,one_mul,map_sub]
  change (X * p).coeff n - p.coeff n = (shift (coeffs p)) n - p.coeff n
  cases n
  · rw [coeff_X_mul_zero]; rfl
  · rw [coeff_X_mul]; rfl

theorem polynomial (p : ℤ[X]) (s : ℕ) :
    coeffs ((X-1)^s * p) = clear s (coeffs p) := by
  induction s generalizing p with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ s ih =>
    rw [pow_succ,mul_assoc,ih,one_step]
    rfl

theorem recurrence (s a : ℕ) : step (count (s+1) a) = - count s a := by
  funext n
  cases n with
  | zero =>
    change 0 - count (s+1) a 0 = -count s a 0
    rw [constant,zero_sub]
  | succ d =>
    change count (s+1) a d - count (s+1) a (d+1) = -count s a (d+1)
    rw [succ]
    abel

theorem clear_monomial (s a : ℕ) :
    clear s (count s a) = (-1 : ℤ)^s • coeffs (X^a) := by
  induction s with
  | zero =>
    rw [pow_zero,one_smul]
    funext d
    change count 0 a d = (X^a : ℤ[X]).coeff d
    rw [none,coeff_X_pow]
  | succ s ih =>
    rw [clear,LinearMap.comp_apply,recurrence,map_neg,ih,pow_succ',mul_smul,neg_one_smul]

def truncate (N : ℕ) (f : Seq) : ℤ[X] :=
  ∑ d ∈ Finset.range (N+1), f d • X^d

theorem reconstruct {N : ℕ} {f : Seq} (h : ∀ d, N < d → f d = 0) :
    coeffs (truncate N f) = f := by
  funext d
  simp only [truncate,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  change (∑ i ∈ Finset.range (N+1), f i • (X^i : ℤ[X]).coeff d) = f d
  simp only [coeff_X_pow, smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h'
    rw [h _ (by simp at h'; omega)]

end Series

end Cumulants

end
end CommutingLifts
