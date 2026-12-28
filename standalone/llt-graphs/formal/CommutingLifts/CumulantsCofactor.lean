module
public import CommutingLifts.CumulantsInvariance

/-!
# Dividing in the polynomial ring and cancelling on genuine Schur coefficients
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

/-- A coefficientwise divisibility test in the actual polynomial ring. -/
theorem divides (w : (V → Fin n) → R) {d : R} (h : ∀ u, d ∣ collect w u) :
    C d ∣ enumerate w := by
  rw [MvPolynomial.as_sum (enumerate w)]
  refine Finset.dvd_sum fun m _ => ?_
  obtain ⟨r,hr⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  change expVec r = m at hr
  subst m
  have he : d ∣ (enumerate w).coeff (expVec r) := by
    by_cases hs : ∑ i, r i = Fintype.card V
    · obtain ⟨u,hu⟩ := realize _ hs
      rw [← hu,coeff_inventory]
      exact h u
    rw [outside w _ hs]
    exact dvd_zero _
  obtain ⟨x,hx⟩ := he
  exact ⟨monomial _ x,by rw [C_mul_monomial,hx]⟩

variable [IsDomain R] {F Q : MvPolynomial (Fin n) R} {d : R}

theorem cancel_symmetric (hd : d ≠ 0) (h : F = C d * Q) (hf : Symmetric F) :
    Symmetric Q := by
  intro σ
  have e := hf σ
  rw [h,map_mul,rename_C] at e
  exact mul_left_cancel₀ (C_ne_zero.mpr hd) e

theorem cancel_schur (hd : d ≠ 0) (h : F = C d * Q) (a : Fin n → ℕ)
    {p : R} (he : d * p = schurCoeff a F) : schurCoeff a Q = p := by
  rw [h,schurCoeff,mul_left_comm,coeff_C_mul] at he
  exact mul_left_cancel₀ hd he.symm

theorem nonzero (s : ℕ) : (Polynomial.X - 1 : Polynomial ℤ)^s ≠ 0 := by
  apply pow_ne_zero
  simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)

end Alternant

end Cumulants

end
end CommutingLifts
