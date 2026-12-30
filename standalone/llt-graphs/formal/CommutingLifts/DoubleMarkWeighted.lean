module
public import CommutingLifts.DoubleMarkTwoCharts
public import CommutingLifts.PowerBridgeDescent

/-!
# Marked insertion and deletion with independent left and right exponents
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace Weighted
open PowerBridge PowerBridge.Descent

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  (z : I → R) (parity : I → Finset I → Bool)
  (K A : I → I → R) (F : Finset I → Finset I → R)

def weighted (X : I → I → R) (l r : ℕ) (i j : I) : R :=
  X i j * z i ^ l * z j ^ r

omit [Fintype I] [DecidableEq I] in
theorem diagonal (l r : ℕ) :
    Descent.diag (weighted z K l r) = fun i => K i i * z i ^ (l+r) := by
  funext i
  simp only [weighted, Descent.diag, pow_add, mul_assoc]

/-- The computation only needs the sum of the exponents.
For the application this sum is two, including both copies of the central root. -/
theorem homotopy (l r t : ℕ) (S : Finset I) :
    contract z parity (weighted z K t 0) (wedge z parity (weighted z A l r) F) S S +
      wedge z parity (weighted z A l r) (contract z parity (weighted z K t 0) F) S S =
        Lines.entry z (fun i => K i i * z i ^ (l+r+t)) (Descent.diag A) * F S S := by
  rw [Descent.homotopy, diagonal, diagonal]
  congr 1
  unfold Lines.entry
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Descent.diag, Nat.add_zero, pow_add]
  ring

theorem complex (t : ℕ) (S : Finset I) :
    contract z parity (weighted z K t 0) (contract z parity (weighted z K t 0) F) S S = 0 := by
  change Descent.diag (contract z parity _ (contract z parity _ F)) S = 0
  rw [contract_diag, contract_diag, Lines.complex]
  rfl

/-- The zero primary block at y=0 acts by a scalar. Only the two diagonal
marked terms can receive a contribution, and their contributions coincide. -/
theorem central {α : Type*} (u v : α)
    (H : α → α → α → α → R) (p : R)
    (hl : ∀ i j k m, H i j k m = -H j i k m)
    (hr : ∀ i j k m, H i j k m = -H i j m k)
    (dl : ∀ i k m, H i i k m = 0) (dr : ∀ i j k, H i j k k = 0) :
    let f := fun i j => p * H u i u j + p * H v i v j
    f u v = 0 ∧ f v u = 0 ∧ f v v - f u u = 0 := by
  dsimp
  simp only [dl, dr, mul_zero, zero_add, add_zero, true_and]
  rw [hl u v u v, hr v u u v, neg_neg, sub_self]

end Weighted

end DoubleMark

end
end CommutingLifts
