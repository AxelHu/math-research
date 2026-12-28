module
public import CommutingLifts.CollisionsRectSupport
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Eliminating cross-block permutations from the second rectangle's bounded support
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


/-- A permutation crossing a cut in one direction crosses in the other. -/
theorem return_cross {I : Type*} [Fintype I] (p : I → Prop) (σ : Perm I)
    (h : ∃ i, p i ∧ ¬ p (σ i)) : ∃ j, ¬ p j ∧ p (σ j) := by
  by_contra he
  let f : I → ℕ := fun i => if p i then 1 else 0
  have hle (i : I) (_ : i ∈ univ) : f (σ i) ≤ f i := by
    by_cases hi : p i
    · unfold f
      rw [ite_eq_left hi]
      split <;> omega
    have hsi : ¬p (σ i) := fun hs => he ⟨i,hi,hs⟩
    simp [f,hi,hsi]
  obtain ⟨i,hi,hs⟩ := h
  exact (sum_lt_sum hle ⟨i,mem_univ i,by simp [f,hi,hs]⟩).ne (Equiv.sum_comp σ f)

def cross (b : ℕ) (σ : Perm (Fin n)) := ∃ i, i.val < b ∧ ¬ (σ i).val < b

variable {a : ℕ}

theorem bounded_shift (t : Fin n →₀ ℕ) (u : Fin n →₀ ℕ)
    (h : (monomial u 1 * poly d c n).coeff t ≠ 0) (i : Fin n) :
    u i ≤ t i ∧ t i ≤ u i + c := by
  rw [coeff_monomial_mul'] at h
  have hu : u ≤ t := Classical.byContradiction fun he => h (ite_eq_right he)
  rw [ite_eq_left hu,one_mul] at h
  have hs := poly_bound _ h i
  have he : (t - u) i + u i = t i := DFunLike.congr_fun (tsub_add_cancel_of_le hu) i
  exact ⟨hu i,by omega⟩

/-- The wide rectangle separates the two sets of exponents. -/
theorem no_cross (h : c ≤ a) (σ : Perm (Fin (b+r))) (hs : cross b σ)
    {z : Fin (b+r) → ℕ} (hz : Antitone z) :
    ((∏ i, powers X (rectangle b a (b+r)) (σ i) i) * poly d c (b+r)).coeff (shifted z) = 0 := by
  let f := fun i => rectangle b a (b+r) (σ i) + deltaVec (σ i)
  change ((∏ i, X i ^ f i) * poly d c (b+r)).coeff (shifted z) = 0
  rw [prod_powers]
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := return_cross (fun i : Fin (b+r) => i.val < b) σ hs
  obtain ⟨i,hi,hi'⟩ := hs
  have h1 := (bounded_shift _ _ hn i).2
  have h2 := (bounded_shift _ _ hn j).1
  have hij : i < j := Nat.lt_of_lt_of_le hi (not_lt.mp hj)
  have h3 := shifted_strict hz hij
  simp only [exponent,f,rect_entry,ite_eq_left hj',ite_eq_right hi',deltaVec] at h1 h2
  omega

end Rect

end Collisions

end
end CommutingLifts
