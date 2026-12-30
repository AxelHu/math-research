module
public import CommutingLifts.BicumulantsMacdonald

/-!
# Schur positivity for the two-color-axis cumulants of single-diagram characteristics
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Alternant Restrictions ChainWeight

/-- A literal finite expansion with the alphabets visible.
The coefficients of each bivariate polynomial are nonnegative integers. -/
def PositiveAfter {n : ℕ} (size : ℕ) (D : Bivar) (F : MvPolynomial (Fin n) Bivar) : Prop :=
  ∃ (s : Finset (Fin n → ℕ)) (Q : (Fin n → ℕ) → Bivar),
    (∀ a ∈ s, Antitone a ∧ (∑ i, a i) = size ∧ ∀ m, 0 ≤ (Q a).coeff m) ∧
      F = MvPolynomial.C D * ∑ a ∈ s, MvPolynomial.C (Q a) * schurPoly Bivar a

theorem positive_expansion {n size : ℕ} {D : Bivar} {F : MvPolynomial (Fin n) Bivar}
    (hs : Alternant.Symmetric F)
    (hz : ∀ a : Fin n → ℕ, (∑ i, a i) ≠ size → schurCoeff a F = 0)
    (hp : ∀ a : Fin n → ℕ, Antitone a →
      ∃ Q : Bivar, (∀ m, 0 ≤ Q.coeff m) ∧ D * Q = schurCoeff a F) :
    PositiveAfter size D F := by
  let := charZeroGr ℤ
  let t := shapes (vandermonde Bivar n * F)
  let s := t.filter fun a => (∑ i, a i) = size
  have h (a : Fin n → ℕ) : ∃ Q : Bivar, a ∈ s →
      (∀ m, 0 ≤ Q.coeff m) ∧ D * Q = schurCoeff a F := by
    by_cases ha : a ∈ s
    · obtain ⟨Q,hQ⟩ := hp a (mem_filter.mp (mem_filter.mp ha).1).2
      exact ⟨Q,fun _ => hQ⟩
    · exact ⟨0,fun e => (ha e).elim⟩
  choose Q hQ using h
  refine ⟨s,Q,fun a ha => ⟨(mem_filter.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2,
    (hQ a ha).1⟩,?_⟩
  refine (schur_expansion hs).trans ?_
  rw [mul_sum]
  refine Eq.trans (sum_subset (show s ⊆ t from filter_subset _ _) ?_).symm ?_
  · intro a ha hna
    have hn : (∑ i, a i) ≠ size := fun he => hna (mem_filter.mpr ⟨ha,he⟩)
    rw [hz _ hn,map_zero,zero_mul]
  · apply sum_congr rfl
    intro a ha
    rw [← (hQ a ha).2,map_mul,mul_assoc]

namespace Painted

variable {B C H : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h s : ℕ} (S : Painted B C H h s) [Fintype B] (K : Type*) [Field K] [CharZero K]

/-- Double color cumulants, divided by the simultaneous row and column factors.
The only geometric input is the factorial rank of each single-diagram pairing. -/
theorem bicumulant [IsAlgClosed K] (hf : FactorialInput K B)
    (d : Fin h → ℕ) (e : Fin s → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hx : Wedge.allowed S.horizontal S.height d)
    (hy : Wedge.allowed S.vertical S.width e) (n : ℕ) :
    PositiveAfter (Fintype.card B) (denominator d e) (S.macdonald K n) := by
  apply positive_expansion (S.symmetric K n)
  · intro a ha
    rw [S.extract_macdonald K a hf]
    simp [schurSum,Packed.off_size _ K a ha]
  · exact fun a ha => S.positive_coeff K a ha hf d e hd he hx hy

end Painted

end Bicumulants

end
end CommutingLifts
