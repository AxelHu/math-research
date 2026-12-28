module
public import CommutingLifts.CumulantsJoin

/-!
# Actual products of bivariate HHL polynomials in the color cumulant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Blocks Alternant Polynomial
variable [LinearOrder T] {p : T → Prop} {n s : ℕ}

variable [Fintype T] (c : T → Clr s) (π : Part s)
attribute [local instance] ChainWeight.partType

/-- Inner variable q, outer variable t. -/
abbrev QT := Polynomial ℤ[X]

def mon (q t : ℕ) : QT := C ((X : ℤ[X]) ^ q) * X^t

theorem mon_prod {J : Type*} [Fintype J] (u v : J → ℕ) :
    ∏ j, mon (u j) (v j) = mon (∑ j, u j) (∑ j, v j) := by
  simp only [mon,prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum]

/-- Modified Macdonald polynomial defined by the HHL filling formula
on the supplied ordered list of column heights. -/
def modified (h : T → ℕ) (n : ℕ) : MvPolynomial (Fin n) QT :=
  enumerate (fun w : Box h → Fin n => mon (inv w) (major (desc w)))

def weight (w : Box h → Fin n) : QT :=
  mon (score c π w (desc w)) (major (desc w))

def numerator (h : T → ℕ) (n : ℕ) : MvPolynomial (Fin n) QT :=
  ∑ ρ : Part s, Series.mu ρ • ∏ j : Quotient ρ, modified (sublist c ρ h j) n


theorem block_formula (h : T → ℕ) (n : ℕ) :
    (∏ j, modified (sublist c π h j) n) =
      enumerate (weight (n := n) (h := h) c π) := by
  unfold modified
  rw [Alternant.product (merge c π h)]
  apply congrArg enumerate
  funext w
  change (∏ j, mon (inv (part c π w j)) (major (desc (part c π w j)))) = _
  rw [mon_prod (fun j => inv (part c π w j)) (fun j => major (desc (part c π w j))),
    major_sum,inv_sum]
  rfl

theorem numerator_eq (h : T → ℕ) (n : ℕ) :
    numerator c h n =
      enumerate (fun w : Box h → Fin n => ∑ ρ : Part s, Series.mu ρ • weight c ρ w) := by
  unfold numerator
  simp_rw [block_formula]
  exact sum_word _ _

end Ribbon

end Cumulants

end
end CommutingLifts
