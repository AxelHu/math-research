module
public import CommutingLifts.CumulantsDual

/-!
# Alternating polynomials are determined by their strict dominant coefficients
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

variable [IsDomain R] [CharZero R]

theorem upper (P : MvPolynomial (Fin n) R) (hp : SkewSym P)
    (x : Fin n →₀ ℕ) (hx : P.coeff x ≠ 0)
    (hm : ∀ y ∈ P.support, toLex (⇑y) ≤ toLex (⇑x)) : StrictAnti x := by
  intro i j e
  let y := expVec (x ∘ swap i j)
  have hy : -P.coeff y = P.coeff x := by
    have f := reindex_coeff P (swap i j) x
    have ee : expVec x = x := Finsupp.ext fun _ => exponent _ _
    rw [hp i j e,symm_swap,ee] at f
    exact f
  have hne : P.coeff y ≠ 0 := fun e' => hx (by rw [← hy,e',neg_zero])
  rcases lt_trichotomy (x j) (x i) with h|h|h
  · exact h
  · have he : y = x := by
      ext k
      change expVec _ k = x k
      rw [exponent,Function.comp_apply]
      by_cases hi : k = i
      · rw [hi,swap_apply_left,h]
      by_cases hj : k = j
      · rw [hj,swap_apply_right,h]
      rw [swap_apply_of_ne_of_ne hi hj]
    rw [he] at hy
    have he' : (2 : R) * P.coeff x = 0 := by
      rw [two_mul,← neg_eq_iff_add_eq_zero]
      exact hy
    exact ((mul_ne_zero two_ne_zero hx) he').elim
  · have hl : toLex (⇑x) < toLex (⇑y) := by
      refine ⟨i,?_,?_⟩
      · intro k hk
        change x k = y k
        simp only [y,exponent,Function.comp_apply,swap_apply_of_ne_of_ne hk.ne (hk.trans e).ne]
      · change x i < y i
        simpa only [y,exponent,Function.comp_apply,swap_apply_left] using h
    exact (hl.not_ge (hm y (MvPolynomial.mem_support_iff.mpr hne))).elim

theorem determined (P : MvPolynomial (Fin n) R) (hp : SkewSym P)
    (h : ∀ a : Fin n → ℕ, Antitone a → P.coeff (shifted a) = 0) : P = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro r
  change P.coeff r = 0
  by_contra hn
  obtain ⟨x,hx,hm⟩ := exists_max_image P.support (fun z => toLex (⇑z))
    ⟨r,MvPolynomial.mem_support_iff.mpr hn⟩
  have hne := MvPolynomial.mem_support_iff.mp hx
  have hs := upper P hp x hne hm
  exact hne ((congrArg (P.coeff ·) (shift_reduce hs)).symm.trans (h _ (reduce_partition hs)))

end Alternant

end Cumulants

end
end CommutingLifts
