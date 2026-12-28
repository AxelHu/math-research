module
public import CommutingLifts.CumulantsTable

/-!
# Actual multivariate determinants in descending power order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

open MvPolynomial
variable {R : Type*} [CommRing R]

def expVec (b : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm b

@[simp] theorem exponent (b : Fin n → ℕ) (i : Fin n) : expVec b i = b i :=
  Finsupp.equivFunOnFinite_symm_apply_apply b i

theorem prod_powers (b : Fin n → ℕ) :
    (∏ i, (X i : MvPolynomial (Fin n) R) ^ b i) = monomial (expVec b) 1 := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_one,one_mul]
  simp

def deltaVec (i : Fin n) := n-1-i.val
def shifted (a : Fin n → ℕ) := expVec fun i => a i + deltaVec i

/-- Determinant with descending exponents. Rows are indexed by powers
and columns by variables, so no reversal sign is needed. -/
def alternant (R : Type*) [CommRing R] (b : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  Matrix.det (Matrix.of fun i j => (X j : MvPolynomial (Fin n) R) ^ (b i))

def vandermonde (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R :=
  alternant R deltaVec

theorem expansion (b : Fin n → ℕ) :
    alternant R b = ∑ σ : Perm (Fin n),
      sign σ • (monomial (expVec (b ∘ σ)) (1:R)) := by
  rw [alternant,Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [← prod_powers]
  rfl

theorem fits_shift (a : Fin n → ℕ) (σ : Perm (Fin n)) (r : Fin n → ℕ) :
    shifted a = expVec (deltaVec ∘ σ) + expVec r ↔ Fits a σ r := by
  rw [Finsupp.ext_iff]
  unfold Fits
  apply forall_congr'
  intro i
  simp only [shifted,add_apply,exponent,Function.comp_apply,deltaVec]
  omega

/-- The ordinary bialternant coefficient [x^(a+δ)] Δ F. -/
def schurCoeff (a : Fin n → ℕ) (F : MvPolynomial (Fin n) R) : R :=
  (vandermonde R n * F).coeff (shifted a)

theorem as_sum (a : Fin n → ℕ) (F : MvPolynomial (Fin n) R) :
    schurCoeff a F = ∑ σ : Perm (Fin n),
      sign σ • (monomial (expVec (deltaVec ∘ σ)) 1 * F).coeff (shifted a) := by
  rw [schurCoeff,vandermonde,expansion,sum_mul,MvPolynomial.coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc]
  rfl

end Alternant

end Cumulants

end
end CommutingLifts
