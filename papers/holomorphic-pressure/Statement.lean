import ProjectiveMultipliers

/-! Independent statement checks. The two geometric tests are written
out as determinants and the matrix trace. The length parameter always
refers to the original spelling, including when a map occurs twice. -/

noncomputable section

namespace ProjectiveStatements

open Matrix ProjectiveMultipliers
open scoped ComplexConjugate

def detLine (A : Lift) (v : Vec) :=
  ((A : Mat) *ᵥ v) 0 * v 1 - ((A : Mat) *ᵥ v) 1 * v 0

def detected (X Y : Lift) : Prop :=
  (X : Mat).trace ^ 2 ≠ conj ((X : Mat).trace ^ 2) ∧
    ∀ v : Vec, v ≠ 0 → detLine X v ≠ 0 ∨ detLine Y v ≠ 0

def works (T : Set Lift) : Prop :=
  T.Finite ∧ T.ncard ≤ 135 ∧
  ∀ X Y : Lift, (∃ v, detLine (X*Y⁻¹) v ≠ 0) →
    ∃ h ∈ T, detected (X*h) (Y*h)

example (S : Subsemigroup Lift) (hs : (S : Set Lift).Nonempty)
    (Z W : Lift) (hZ : Z ∈ Subgroup.closure (S : Set Lift))
    (hW : W ∈ Subgroup.closure (S : Set Lift))
    (z : ℂ) (hdiag : (Z : Mat) = diagonal ![z,z⁻¹])
    (hfull : ∀ i j, (W : Mat) i j ≠ 0) (hz : 1 < ‖z‖) (hrot : z^2 ≠ conj (z^2)) :
    ∃ T : Set Lift, T ⊆ S ∧ works T :=
  positive_connectors S hs ⟨Z,W,z,hZ,hW,hdiag,hfull,hz,hrot⟩

example (L : Layers Lift) (Z W : Lift)
    (hZ : ∃ d e, Signed L Z d e) (hW : ∃ d e, Signed L W d e)
    (z : ℂ) (hdiag : (Z : Mat) = diagonal ![z,z⁻¹])
    (hfull : ∀ i j, (W : Mat) i j ≠ 0) (hz : 1 < ‖z‖) (hrot : z^2 ≠ conj (z^2)) :
    ∃ N, ∀ n ≥ N, ∃ T : Set Lift, T ⊆ L.level n ∧ works T :=
  prescribed_length L ⟨Z,W,z,hZ,hW,hdiag,hfull,hz,hrot⟩

example (L : Layers Lift) (Z W : Lift)
    (hZ : ∃ d e, Signed L Z d e) (hW : ∃ d e, Signed L W d e)
    (z : ℂ) (hdiag : (Z : Mat) = diagonal ![z,z⁻¹])
    (hfull : ∀ i j, (W : Mat) i j ≠ 0) (hz : 1 < ‖z‖) (hrot : z^2 ≠ conj (z^2)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧
      (∃ k, Signed L (Z^j*W*(Z^j)⁻¹*W⁻¹) k k) ∧
      ((Z^j*W*(Z^j)⁻¹*W⁻¹ : Lift) : Mat).trace ^ 2 ≠
        conj (((Z^j*W*(Z^j)⁻¹*W⁻¹ : Lift) : Mat).trace ^ 2) :=
  four_commutators L ⟨Z,W,z,hZ,hW,hdiag,hfull,hz,hrot⟩

example (A B z : ℂ) (ha : A ≠ 0) (hz : 1 < ‖z‖) (hrot : z^2 ≠ conj (z^2)) :
    ∃ j < 5, (A*z^j + B*z⁻¹^j)^2 ≠ conj ((A*z^j + B*z⁻¹^j)^2) :=
  nonreal_five B ha hz hrot

example (H : Fin 6 → Lift) :
    ∃ X : Mat, X ≠ 0 ∧ X.det.im = 0 ∧ ∀ i, ((X * (H i : Mat)).trace^2).im = 0 :=
  six_real H

example (H : Fin 6 → Lift)
    (hs : ∀ X : Mat, X ≠ 0 → (∀ i, ((X * (H i : Mat)).trace^2).im = 0) → X.det ≠ 0)
    (A B : Lift) :
    ∃ X Y : Lift, (∃ p, detLine (X * Y⁻¹) p ≠ 0) ∧
      (∀ i, ((X * H i : Lift) : Mat).trace ^ 2 = conj (((X * H i : Lift) : Mat).trace ^ 2)) ∧
      (¬ ∀ p : Vec, p ≠ 0 → detLine (X*A) p ≠ 0 ∨ detLine (Y*A) p ≠ 0) ∧
      (¬ ∀ p : Vec, p ≠ 0 → detLine (X*B) p ≠ 0 ∨ detLine (Y*B) p ≠ 0) :=
  eight_fail (H := H) hs A B

end ProjectiveStatements
