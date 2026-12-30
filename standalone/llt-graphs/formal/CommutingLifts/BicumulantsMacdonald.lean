module
public import CommutingLifts.BicumulantsFactor
public import CommutingLifts.CumulantsSchurPolynomial

/-!
# The two-axis numerator as an actual polynomial in the alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Alternant Restrictions ChainWeight

namespace Packed
variable {B G : Type*} [Fintype B] [Fintype G] (D : Packed B G)
  (K : Type*) [Field K] (n : ℕ)

def factors : MvPolynomial (Fin n) Bivar :=
  ∏ i, (D.diagram i).frob K n

theorem factors_symmetric [CharZero K] : Alternant.Symmetric (D.factors K n) := by
  intro σ
  simp only [factors,map_prod,Packed.frob_symmetric _ K n σ]

theorem factors_eq [CharZero K] (hf : FactorialInput K B) :
    D.factors K n = D.frob K n := (D.frob_product hf n).symm

end Packed

namespace Painted
variable {B C H : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h s : ℕ} (S : Painted B C H h s) [Fintype B] (K : Type*) [Field K]
  {n : ℕ} (a : Fin n → ℕ)

attribute [local instance] ChainWeight.partType

/-- Each factor is a single-diagram Frobenius polynomial. A block is
named by a color representative. Unused names have the empty diagram. -/
def macdonald (n : ℕ) : MvPolynomial (Fin n) Bivar :=
  ∑ p : Part h, ∑ q : Part s, (weight p * weight q) •
    (S.diagrams (p,q)).factors K n

variable [CharZero K]

theorem symmetric (n : ℕ) : Alternant.Symmetric (S.macdonald K n) := by
  intro σ
  simp only [macdonald,map_sum,map_zsmul,Packed.factors_symmetric _ K n σ]

theorem extract_macdonald (hf : FactorialInput K B) :
    schurCoeff a (S.macdonald K n) = S.schurSum K a := by
  simp only [macdonald,schurSum,schurCoeff,mul_sum,
    mul_smul_comm,MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_smul,_root_.smul_apply]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  rw [Packed.factors_eq _ _ _ hf]
  exact congrArg ((weight p * weight q) • ·) ((S.diagrams (p,q)).frob_schur K a)

theorem positive_coeff [IsAlgClosed K] (ha : Antitone a) (hf : FactorialInput K B)
    (d : Fin h → ℕ) (e : Fin s → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hx : Wedge.allowed S.horizontal S.height d)
    (hy : Wedge.allowed S.vertical S.width e) :
    ∃ Q : Bivar, (∀ m, 0 ≤ Q.coeff m) ∧
      denominator d e * Q = schurCoeff a (S.macdonald K n) := by
  rw [S.extract_macdonald K a hf]
  exact S.schur K a ha hf d e hd he hx hy

end Painted

end Bicumulants

end
end CommutingLifts
