module
public import CommutingLifts.MatroidTestsRookWeight

/-!
# Binary specializations of the filling enumerator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Alternant Polynomial

variable {s d : ℕ} {V : Type*} [Fintype V]

def binary (x y : ℤ) : MvPolynomial (Fin 2) ℤ[X] →+* ℤ :=
  MvPolynomial.eval₂Hom (evalRingHom 2) ![x,y]

theorem binary_symm {H : MvPolynomial (Fin 2) ℤ[X]} (h : Symmetric H) (x y : ℤ) :
    binary x y H = binary y x H := by
  let e := Equiv.swap (0 : Fin 2) 1
  have he : ![x,y] ∘ e = ![y,x] := by
    funext i
    fin_cases i <;> simp [e]
  unfold binary
  conv_lhs => rw [← h e, MvPolynomial.eval₂Hom_rename, he]

def word (x y : ℤ) (w : V → Fin 2) : ℤ := ∏ i, ![x,y] (w i)

theorem binary_monomial (x y : ℤ) (w : V → Fin 2) (p : ℤ[X]) :
    binary x y (MvPolynomial.monomial (expVec (freq w)) p) = word x y w * eval 2 p := by
  rw [binary, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    mul_comm, word, ← Fintype.prod_fiberwise w]
  congr 1
  apply prod_congr rfl
  intro i _
  have hw (j : {v // w v = i}) : w j.val = i := j.property
  simp only [exponent, hw, prod_const, card_univ]
  rw [← Alternant.fiber w i]
  congr 2
  exact Subsingleton.elim _ _

namespace Rooks

variable (R : Rooks s V) (o : OrderCode s)

def test (f : Bag s → ℤ) (x y : ℤ) : ℤ :=
  ∑ w : V → Fin 2, word x y w * f (R.inversions o w)

theorem actual (A : OnPairs s d) (x y : ℤ) :
    binary x y (A.psi (R.setting o) 2) = R.test o A.count x y := by
  unfold OnPairs.psi enumerate test
  rw [map_sum]
  change (∑ w : V → Fin 2, binary x y (MvPolynomial.monomial (expVec (freq w))
    (A.weight (R.setting o) w))) = _
  simp_rw [binary_monomial, R.weight_at_two o]

end Rooks

end MatroidTests

end
end CommutingLifts
