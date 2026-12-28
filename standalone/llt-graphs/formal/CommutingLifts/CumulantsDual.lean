module
public import CommutingLifts.CumulantsStrict
public import CommutingLifts.CumulantsSymmetric

/-!
# Bialternant duality and the sign of a column transposition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

open MvPolynomial
variable {R : Type*} [CommRing R]

def minor (R : Type*) [CommRing R] (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  alternant R (shifted a)

/-- The descending-exponent alternant duality, with no global sign. -/
theorem dual {b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b) :
    (minor R b).coeff (shifted a) = if b = a then 1 else 0 := by
  rw [minor,expansion,MvPolynomial.coeff_sum,sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [sign_one,one_smul,coeff_monomial]
    by_cases h : b = a
    · subst b
      have he : shifted a = expVec (shifted a ∘ (1 : Perm (Fin n))) :=
        Finsupp.ext fun i => (exponent _ i).symm
      rw [ite_eq_left he,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right (fun e => h (match_shift ha hb e).2.symm)]
  · intro σ _ hs
    have e : shifted a ≠ expVec (shifted b ∘ σ) :=
      fun he => hs (match_shift ha hb he).1
    rw [smul_monomial,coeff_monomial,ite_eq_right e]

def SkewSym (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ i j : Fin n, i < j → rename (swap i j) P = -P

theorem minor_skew (b : Fin n → ℕ) : SkewSym (alternant R b) := by
  intro i j h
  let M := Matrix.of fun k l => (X l : MvPolynomial (Fin n) R) ^ b k
  let f := rename (swap i j) (R := R)
  have he : f.mapMatrix M = M.submatrix id (swap i j) := by
    apply Matrix.ext
    intro k l
    change f (X l ^ b k) = X (swap i j l) ^ b k
    rw [map_pow,rename_X]
  change f M.det = -M.det
  rw [AlgHom.map_det,he,Matrix.det_permute',Perm.sign_swap h.ne]
  simp

end Alternant

end Cumulants

end
end CommutingLifts
