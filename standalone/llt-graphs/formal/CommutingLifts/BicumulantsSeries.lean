module
public import CommutingLifts.BicumulantsPackets
public import CommutingLifts.BicumulantsFinite

/-!
# Polynomial multiplication by all row and column factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions ChainWeight AddMonoidAlgebra
attribute [local instance] ChainWeight.partType

/-- Integral bivariate polynomials, written as finite coefficient families. -/
abbrev Bivar := AddMonoidAlgebra ℤ Bi

def character {I : Type*} [Fintype I] (w : I → Bi) : Bivar :=
  ∑ i, single (w i) 1

theorem character_coeff {I : Type*} [Fintype I] (w : I → Bi) (d : Bi) :
    (character w).coeff d = ∑ i, if w i = d then 1 else 0 := by
  simp [character,coeff_sum,Finsupp.single_apply,eq_comm]

namespace Scale
variable {s : ℕ} {I : Type*} [Fintype I]
  (A : Scale s) (w : Part s → I → Bi)

/-- Factors are q^(order i) - 1 or t^(order i) - 1. -/
def factor (i : Fin s) : Bivar := single (A.step i) 1 - 1

def transform (S : Finset (Fin s)) (d : Bi) : ℤ :=
  ∑ p, weight p * ∑ j, A.count S (w p j) d

theorem transform_empty (d : Bi) :
    Cover.coefficient A w d = (-1 : ℤ)^s * A.transform w ∅ d := by
  simp [transform,count_empty,Cover.coefficient,Cover.value,ChainWeight.factorial]

theorem transform_step (S : Finset (Fin s)) (i : Fin s) (hi : i ∉ S) (d : Bi) :
    A.transform w (insert i S) (A.step i + d) =
      A.transform w S (A.step i + d) - A.transform w S d := by
  simp only [transform,count_step _ _ _ _ _ hi,sum_sub_distrib,mul_sub]

theorem partial_product (Q : Bivar)
    (hq : ∀ d, Q.coeff d = Cover.coefficient A w d) (S : Finset (Fin s)) (d : Bi) :
    ((∏ i ∈ S, A.factor i) * Q).coeff d =
      (-1 : ℤ) ^ (s + S.card) * A.transform w S d := by
  induction S using Finset.induction_on generalizing d with
  | empty => rw [prod_empty,one_mul,hq,transform_empty,card_empty,Nat.add_zero]
  | @insert i S hi ih =>
    rw [prod_insert hi,mul_assoc,factor,sub_mul,one_mul,coeff_sub,sub_apply,
      card_insert_of_notMem hi,← Nat.add_assoc,pow_succ]
    by_cases h : ∃ u, A.step i + u = d
    · obtain ⟨u,rfl⟩ := h
      rw [coeff_single_mul_add,one_mul,ih,ih,A.transform_step w S i hi]
      ring
    · push Not at h
      rw [coeff_single_mul_of_forall_add_ne _ _ h,ih]
      have he : A.transform w (insert i S) d = A.transform w S d := by
        simp only [transform,A.count_low _ _ _ _ h]
      rw [he]
      ring

theorem restore (Q : Bivar)
    (hq : ∀ d, Q.coeff d = Cover.coefficient A w d) :
    (∏ i, A.factor i) * Q = ∑ p, (weight p) • character (w p) := by
  apply AddMonoidAlgebra.ext
  ext d
  rw [A.partial_product w Q hq,card_univ,Fintype.card_fin,← two_mul s,pow_mul]
  simp only [coeff_sum,coeff_smul]
  simp [transform,count_all,character_coeff]

end Scale

end Bicumulants

end
end CommutingLifts
