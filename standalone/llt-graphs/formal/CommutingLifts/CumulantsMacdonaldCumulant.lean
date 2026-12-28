module
public import CommutingLifts.CumulantsCofactor
public import CommutingLifts.CumulantsBialternant

/-!
# The normalized Macdonald cumulant and its complete Schur expansion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Alternant Polynomial ColorTable Restrictions Finset
open scoped Classical
variable {T : Type*} [LinearOrder T] [Fintype T] {h : T → ℕ} {s n : ℕ}
    (c : T → Clr s)

theorem divide_weight (u : Box h → Fin n) :
    C ((X-1)^s : ℤ[X]) ∣ collect (full c) u := by
  rw [Polynomial.as_sum_range_C_mul_X_pow (collect (full c) u)]
  refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
  rw [full_coeff,by_major]
  have he : ((X-1)^s : ℤ[X]) ∣
      (∑ m : Mask h, if major m = k then (m.setup c).alternating u else 0) := by
    apply Finset.dvd_sum
    intro m _
    split
    · obtain ⟨N,hn⟩ := (m.setup c).bounded ℚ
      exact ⟨_,((m.setup c).polynomial_formula hn u).symm⟩
    · exact dvd_zero _
  exact map_dvd C he

theorem divides (h : T → ℕ) (n : ℕ) :
    MvPolynomial.C (C ((X-1)^s : ℤ[X])) ∣ numerator c h n := by
  rw [numerator_eq]
  exact Alternant.divides (full c) (divide_weight c)

end Ribbon

namespace Input.Rows
open Alternant Polynomial Ribbon
variable {s n H : ℕ} (A : Rows s H)

/-- Unconditional in the HHL definition. The quotient is an actual
symmetric polynomial, its Schur coefficients lift from ℕ[q,t], and
the entire polynomial is recovered by the bialternant identity. -/
theorem macdonald_cumulant (n : ℕ) :
    ∃ F : MvPolynomial (Fin n) QT,
      A.raw n = MvPolynomial.C (C ((X-1)^s : ℤ[X])) * F ∧
      Symmetric F ∧
      (∀ a : Fin n → ℕ, Antitone a →
        ∃ p : Polynomial ℕ[X], schurCoeff a F = liftQT p) ∧
      vandermonde QT n * F = ∑ a ∈ shapes (vandermonde QT n * F),
        MvPolynomial.C (schurCoeff a F) * minor QT a := by
  have hd : C ((X-1)^s : ℤ[X]) ≠ 0 := C_ne_zero.mpr (Alternant.nonzero s)
  have hf : MvPolynomial.C (C ((X-1)^s : ℤ[X])) ∣ A.raw n := by
    rw [raw_eq]
    exact Ribbon.divides _ _ _
  obtain ⟨F,hF⟩ := hf
  have hs := cancel_symmetric hd hF (A.symmetric n)
  refine ⟨F,hF,hs,?_,reconstruct hs⟩
  intro a ha
  obtain ⟨p,hp⟩ := A.Macdonald ha
  exact ⟨p,cancel_schur hd hF a hp⟩

end Input.Rows

end Cumulants

end
end CommutingLifts
