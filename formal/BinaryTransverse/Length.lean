import BinaryTransverse.Blocks
import BinaryTransverse.Series

/-! Numerical implication of the squarefree rank lower bounds,
the characteristic-zero identities, and the positive lower bound. -/
namespace BinaryTransverse
open Finset

theorem eleven (H sf : ℕ → ℕ) (aug arrow nullity : ℕ)
    (known : ∀ q < 40, (H q : ℤ) = layer q)
    (cert : ∀ w < 99, bound w ≤ sf w)
    (lift : 2 * (Nat.choose 60 6 - Nat.choose 55 6) + ∑ w ∈ range 99, sf w ≤ aug)
    (rows : arrow + 2 * (Nat.choose 60 6 - Nat.choose 45 6) = aug)
    (rk : nullity + arrow = Nat.choose 45 5)
    (survives : 0 < H 40) (semicontinuity : H 40 ≤ nullity) :
    H 40 = 1 ∧ nullity = 1 ∧ arrow = 1221758 ∧
    (∑ q ∈ range 41, H q) = 18790235519409189638234 ∧
    (∀ w < 99, sf w = bound w) := by
  obtain ⟨h,n,a,_,blocks⟩ :=
    exact_blocks sf aug arrow nullity (H 40) cert lift rows rk survives semicontinuity
  exact ⟨h,n,a,length_from_layers H known h,blocks⟩

end BinaryTransverse
