module
public import CommutingLifts.MatroidTestsBinary
public import CommutingLifts.MatroidTestsExpansion

/-!
# Schur positivity implies the numerical binary test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Alternant Polynomial

variable {n m : ℕ}

theorem Positive.symmetric {H : MvPolynomial (Fin n) ℤ[X]} (h : Positive m H) :
    Symmetric H := by
  obtain ⟨p,_,rfl⟩ := h
  intro σ
  rw [map_sum]
  exact sum_congr rfl fun a _ => by rw [map_mul, MvPolynomial.rename_C, schur_symmetric a σ]

theorem binary_schur (a : Fin 2 → ℕ) :
    binary 2 1 (schurPoly ℤ[X] a) = 2^(a 0+1) - 2^(a 1) := by
  have hm := congrArg (binary 2 1) (delta_schur (R := ℤ[X]) a)
  rw [map_mul, vandermonde, minor, alternant, alternant, Matrix.det_fin_two,
    Matrix.det_fin_two] at hm
  norm_num [binary, deltaVec, shifted, MvPolynomial.eval₂Hom_X] at hm
  exact hm

theorem Positive.binary_nonneg {H : MvPolynomial (Fin 2) ℤ[X]} (h : Positive m H) :
    0 ≤ binary 2 1 H := by
  obtain ⟨p,_,rfl⟩ := h
  rw [map_sum]
  apply sum_nonneg
  intro a ha
  have hle := (member.mp ha).1 (show (0 : Fin 2) ≤ 1 by decide)
  rw [map_mul, binary_schur]
  apply mul_nonneg
  · rw [binary, MvPolynomial.eval₂Hom_C]
    change 0 ≤ eval (2 : ℤ) ((p a).map (Nat.castRingHom ℤ))
    rw [eval_map,
      show (2 : ℤ) = (Nat.castRingHom ℤ) (2 : ℕ) by simp, eval₂_at_apply]
    exact Nat.cast_nonneg _
  · exact sub_nonneg.mpr (pow_le_pow_right₀ (by decide) (Nat.le_succ_of_le hle))

end MatroidTests

end
end CommutingLifts
