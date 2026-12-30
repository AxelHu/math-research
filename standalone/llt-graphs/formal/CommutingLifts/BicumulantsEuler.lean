module
public import CommutingLifts.BicumulantsSlice

/-!
# Bigraded Euler characteristic of a substituted family
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Chains Coordinate Matrix Restrictions
namespace Cover

variable {s : ℕ} {I K : Type*} [Fintype I] [Field K] (F : Cover K s I)
variable (A : Scale s) (w : Part s → I → Bi) (d : Bi)

attribute [local instance] ChainWeight.partType ChainWeight.cellType

abbrev Top :=
  Term A w d K (s+1) ⧸ LinearMap.range (F.diff A w d s)

def value (π : Part s) : ℤ :=
  ∑ i, (Fintype.card (A.Mon (w π i) d) : ℤ)

/-- The signed Möbius sum, divided by the cyclotomic denominators as a series. -/
def coefficient : ℤ :=
  (-1 : ℤ)^s * ∑ π : Part s,
    ((-1 : ℤ)^(blocks π - 1) * (blocks π - 1).factorial) * value A w d π

theorem rank_term (n : ℕ) :
    (finrank K (Term A w d K n) : ℤ) =
      ∑ l : Cell (Part s) n, value A w d (l.val.headD ⊤) := by
  rw [Module.finrank_pi]
  simp only [Token,Fintype.card_sigma,Nat.cast_sum,value]

theorem rank_top (ha : F.Away) (h : F.Graded A w) :
    (finrank K (F.Top A w d) : ℤ) = coefficient A w d := by
  have he := (F.finiteComplex A w d h).frontier (F.below A w d ha h) s le_rfl
  change _ = -((-1 : ℤ)^s * finrank K (LinearMap.range (F.diff A w d s))) at he
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (F.diff A w d s))
  change finrank K (F.Top A w d) + _ = _ at hq
  rw [coefficient,← ChainWeight.euler_int]
  simp_rw [← rank_term (K := K) A w d]
  rw [Finset.sum_range_succ, he, ← hq,Nat.cast_add,← mul_neg,← mul_add,← mul_assoc,
    ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  abel

end Cover

end Bicumulants

end
end CommutingLifts
