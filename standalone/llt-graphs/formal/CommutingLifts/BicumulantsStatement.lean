module
public import CommutingLifts.BicumulantsPeriodFactors

/-!
# The simultaneous divisors theorem in q, t and the alphabet variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions Chains ChainWeight
attribute [local instance] ChainWeight.partType

def mobius {h : ℕ} (p : Part h) : ℤ :=
  (-1 : ℤ)^(blocks p - 1) * (blocks p - 1).factorial

namespace Painted
variable {B C H : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h s : ℕ} (S : Painted B C H h s) [Fintype B] (K : Type*) [Field K]

/-- The two independent partition sums. The single-shape polynomials are
defined by the apolar Frobenius formula, with q horizontal and t vertical. -/
def joint (n : ℕ) : MvPolynomial (Fin n) Bivar :=
  ∑ p : Part h, ∑ r : Part s, (mobius p * mobius r) • (S.diagrams (p,r)).factors K n

theorem joint_eq (n : ℕ) : S.joint K n = S.macdonald K n := by
  simp only [joint,macdonald,mobius,ChainWeight.factorial]

variable [CharZero K] [IsAlgClosed K]

theorem simultaneous (hf : FactorialInput K B)
    (d : Fin h → ℕ) (e : Fin s → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hx : Wedge.allowed S.horizontal S.height d)
    (hy : Wedge.allowed S.vertical S.width e) (n : ℕ) :
    let D := ((q-1)^h * (t-1)^s) *
      ((∏ i, bracket q (d i)) * ∏ j, bracket t (e j))
    D ≠ 0 ∧ PositiveAfter (Fintype.card B) D (S.joint K n) := by
  dsimp only
  rw [← denominator_eq,joint_eq]
  exact ⟨denominator_ne d e hd he,S.bicumulant K hf d e hd he hx hy n⟩

/-- Basic bicumulants with no divisibility conditions on the two colorings. -/
theorem ordinary (hf : FactorialInput K B) (n : ℕ) :
    PositiveAfter (Fintype.card B) ((q-1)^h * (t-1)^s) (S.joint K n) := by
  have ht := (S.simultaneous K hf (fun _ => 1) (fun _ => 1)
    (fun _ => Nat.zero_lt_one) (fun _ => Nat.zero_lt_one)
    (fun _ _ => one_dvd _) (fun _ _ => one_dvd _) n).2
  simpa [bracket] using ht

end Painted

end Bicumulants

end
end CommutingLifts
