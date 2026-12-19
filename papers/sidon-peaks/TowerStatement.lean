import SidonPeaks
import Mathlib.FieldTheory.AlgebraicClosure

/-! The ambient tower in Section 2, in an actual common algebraic closure
of the prime field. The order and containment conclusions do not assume
any of the field intersections. -/

open SidonPeaks.FieldTower

noncomputable section
namespace SidonPeaksTowerStatement

variable (p : ℕ) [Fact p.Prime]

theorem cyclic_tower {e : ℕ} (he : e ≠ 0) (i : ℕ) :
    let E := AlgebraicClosure (ZMod p)
    let Q := (p^e)^(2^i)
    let H₁ := oddGroup p E e i
    let H₂ := evenGroup p E e i
    H₁ ≤ H₂ ∧ H₂ ≤ oddGroup p E e (i+1) ∧
    IsCyclic H₁ ∧ IsCyclic H₂ ∧ Nat.card H₁ = Q^6-1 ∧
    Nat.card H₂ = (Q^6-1)*(Q^2+1) :=
  alternating_chain p (AlgebraicClosure (ZMod p)) he i

#print axioms cyclic_tower

end SidonPeaksTowerStatement
