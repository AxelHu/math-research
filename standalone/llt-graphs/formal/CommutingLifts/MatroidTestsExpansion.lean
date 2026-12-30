module
public import CommutingLifts.CumulantsPositive

/-!
# Simultaneous nonnegative coefficient polynomials on any finite alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Alternant Polynomial

/-- Nonnegative integral Schur expansion with its actual coefficients
and the prescribed homogeneous degree. -/
def Positive {n : ℕ} (m : ℕ) (H : MvPolynomial (Fin n) ℤ[X]) : Prop :=
  ∃ p : (Fin n → ℕ) → ℕ[X],
    (∀ a, Antitone a → schurCoeff a H = (p a).map (Nat.castRingHom ℤ)) ∧
    H = ∑ a ∈ partitions n m,
      MvPolynomial.C ((p a).map (Nat.castRingHom ℤ)) * schurPoly ℤ[X] a

variable {n : ℕ} {V : Type*} [Fintype V] (w v : (V → Fin n) → ℤ[X])

theorem positive (hs : Symmetric (enumerate w))
    (hc : ∀ a, Antitone a → ∀ j, 0 ≤ (schurCoeff a (enumerate w)).coeff j) :
    Positive (Fintype.card V) (enumerate w) := by
  refine positive_expansion (fun p : ℕ[X] => p.map (Nat.castRingHom ℤ)) w
    (one_ne_zero : (1 : ℤ[X]) ≠ 0) (by rw [map_one,one_mul]) hs ?_
  intro a ha
  obtain ⟨p,hp⟩ := natural _ (hc a ha)
  exact ⟨p,hp.symm⟩

theorem positive_sub (hw : Symmetric (enumerate w)) (hv : Symmetric (enumerate v))
    (hc : ∀ a, Antitone a → ∀ j,
      (schurCoeff a (enumerate v)).coeff j ≤ (schurCoeff a (enumerate w)).coeff j) :
    Positive (Fintype.card V) (enumerate w - enumerate v) := by
  have he : enumerate (w-v) = enumerate w - enumerate v := by
    simp only [enumerate, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  have hs : Symmetric (enumerate w - enumerate v) := by
    intro σ
    rw [map_sub,hw σ,hv σ]
  rw [← he]
  apply positive
  · rwa [he]
  intro a ha j
  rw [he, schurCoeff, mul_sub, AddMonoidAlgebra.coeff_sub, _root_.sub_apply, Polynomial.coeff_sub]
  exact sub_nonneg.mpr (hc a ha j)

end MatroidTests

end
end CommutingLifts
