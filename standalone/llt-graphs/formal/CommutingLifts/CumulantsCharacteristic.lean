module
public import CommutingLifts.CumulantsGraded
public import CommutingLifts.CumulantsSlice
public import CommutingLifts.CumulantsMobius

/-!
# The graded cokernel counts the actual shifted word cumulant coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System

open Chains Coordinate Matrix Degree
open scoped Classical

variable {s : ℕ} {I J K : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [Field K] (F : System K s I) (G : System K s J)

variable (w : Part s → I → ℕ) (d : ℕ)

open Module

attribute [local instance] ChainWeight.partType ChainWeight.cellType

abbrev Top {K : Type*} [CommRing K] [IsDomain K] (F : System K s I)
    (w : Part s → I → ℕ) (d : ℕ) :=
  Term w d K (s+1) ⧸ LinearMap.range (F.diff w d s)

def value (π : Part s) : ℤ :=
  ∑ i, (Fintype.card (Mon (Fin s) (w π i) d) : ℤ)

/-- Coefficient of q^d with (1-q)^(-s) expanded as the series of
monomials in the s remaining variables. The sign accounts for q-1. -/
def coefficient : ℤ :=
  (-1 : ℤ)^s * ∑ π : Part s,
    ((-1 : ℤ)^(blocks π - 1) * (blocks π - 1).factorial) * value w d π

omit [LinearOrder I] in
theorem rank_term (n : ℕ) :
    (finrank K (Term w d K n) : ℤ) =
      ∑ l : Cell (Part s) n, value w d (l.val.headD ⊤) := by
  rw [Module.finrank_pi]
  simp only [Token,Fintype.card_sigma,Nat.cast_sum,value]

theorem rank_top (h : F.Graded w) :
    (finrank K (F.Top w d) : ℤ) = coefficient w d := by
  have he := (F.finiteComplex w d h).frontier (F.below w d h) s le_rfl
  change _ = -((-1 : ℤ)^s * finrank K (LinearMap.range (F.diff w d s))) at he
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (F.diff w d s))
  change finrank K (F.Top w d) + _ = _ at hq
  rw [coefficient,← ChainWeight.euler_int]
  simp_rw [← rank_term (K := K) w d]
  rw [Finset.sum_range_succ, he, ← hq,Nat.cast_add,← mul_neg,← mul_add,← mul_assoc,
    ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  abel

end Restrictions.System
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [Field K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [LinearOrder L]

open Restrictions PairTable Elimination
variable [Fintype L] [Fintype T] {s : ℕ}

open Degree Coordinate Matrix
variable (c : T → Clr s) (b : Pairs T → ℕ) (hb : ∀ t, b t ≤ g.minimum t)

open Module

def coeff (d : ℕ) := System.coefficient (g.exponent A c b) d

abbrev piece (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] (d : ℕ) :=
  (g.system A c b hb K).Top (g.exponent A c b) d

theorem characteristic (d : ℕ) :
    (finrank K (g.piece A c b hb K d) : ℤ) = g.coeff A c b d :=
  (g.system A c b hb K).rank_top _ _ (g.grade A c b hb)

include hb in
theorem monomial_positive (d : ℕ) : 0 ≤ g.coeff A c b d := by
  rw [← g.characteristic (K := ℚ) A c b hb d]
  exact Int.natCast_nonneg _

end Grid

end Cumulants

end
end CommutingLifts
