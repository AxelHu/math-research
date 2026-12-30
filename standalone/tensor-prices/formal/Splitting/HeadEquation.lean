module
public import Splitting.SplitIntertwiner

/-!
# The one-step intertwining equation is intrinsic to the graded map
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

variable (P : System I R) (Q : System J R)

def exceptional (i : I) (j : J) :=
  P.kind 3 5 i ∧ Q.kind 0 2 j ∧ Q.h j = P.h i + 1

instance (i : I) (j : J) : Decidable (exceptional P Q i j) := by
  unfold exceptional
  infer_instance

def headSlot (i : I) (j : J) :=
  P.h i = Q.h j ∧ P.a i ≤ Q.a j ∧ P.b i ≤ Q.b j

def Head (Z : Matrix I J k) := ∀ i j, Z i j ≠ 0 → headSlot P Q i j

private lemma left_test {i s : I} {j : J} (hp : P.L i s ≠ 0) (hs : headSlot P Q s j) :
    ((P.kind 3 5 i ∧ P.kind 0 2 s ∧ P.h s = P.h i + 1) ∧
      (P.kind 0 2 s ∧ Q.kind 0 2 j ∧ P.h s = Q.h j)) ↔ exceptional P Q i j := by
  have h := P.inc i s hp
  unfold headSlot at hs
  unfold exceptional System.kind
  omega

private lemma right_test {i : I} {j s : J} (hs : headSlot P Q i s) (hq : Q.L s j ≠ 0) :
    ((P.kind 3 5 i ∧ Q.kind 3 5 s ∧ P.h i = Q.h s) ∧
      (Q.kind 3 5 s ∧ Q.kind 0 2 j ∧ Q.h j = Q.h s + 1)) ↔ exceptional P Q i j := by
  have h := Q.inc s j hq
  have hb := Q.bound s
  unfold headSlot at hs
  unfold exceptional System.kind
  omega

private lemma masked_product (x y : k) (a b c : Prop) [Decidable a] [Decidable b]
    [Decidable c] (h : x ≠ 0 → y ≠ 0 → ((a ∧ b) ↔ c)) :
    (if a then x else 0) * (if b then y else 0) = if c then x * y else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases ha : a <;> by_cases hb : b <;> simp [← h hx hy, ha, hb]

variable [Fintype I] [Fintype J]

def commutes (π : R →+* k) (Z : Matrix I J k) :=
  P.special.map π * diagonalPart P Q 0 2 Z = diagonalPart P Q 3 5 Z * Q.special.map π

theorem head_equation (π : R →+* k) (Z : Matrix I J k) (hz : Head P Q Z) :
    commutes P Q π Z ↔
      ∀ i j, exceptional P Q i j →
        (P.L.map π * Z) i j = (Z * Q.L.map π) i j := by
  have lhs (i : I) (j : J) :
      (P.special.map π * diagonalPart P Q 0 2 Z) i j =
        if exceptional P Q i j then (P.L.map π * Z) i j else 0 := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have eq (s : I) :
        P.special.map π i s * diagonalPart P Q 0 2 Z s j =
          if exceptional P Q i j then P.L.map π i s * Z s j else 0 := by
      simp only [System.special, diagonalPart, Matrix.map_apply, Matrix.of_apply, apply_ite π,
        map_zero]
      apply masked_product
      intro h₁ h₂
      exact left_test P Q (fun hn => h₁ (by rw [hn, map_zero])) (hz _ _ h₂)
    simp_rw [eq]
    rw [sum_ite_irrel, sum_const_zero]
  have rhs (i : I) (j : J) :
      (diagonalPart P Q 3 5 Z * Q.special.map π) i j =
        if exceptional P Q i j then (Z * Q.L.map π) i j else 0 := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have eq (s : J) :
        diagonalPart P Q 3 5 Z i s * Q.special.map π s j =
          if exceptional P Q i j then Z i s * Q.L.map π s j else 0 := by
      simp only [System.special, diagonalPart, Matrix.map_apply, Matrix.of_apply, apply_ite π,
        map_zero]
      apply masked_product
      intro h₁ h₂
      exact right_test P Q (hz _ _ h₁) (fun hn => h₂ (by rw [hn, map_zero]))
    simp_rw [eq]
    rw [sum_ite_irrel, sum_const_zero]
  unfold commutes
  constructor
  · intro h i j hex
    have eq := congrArg (fun X => X i j) h
    simp only [lhs, rhs, hex, ↓reduceIte] at eq
    exact eq
  · intro h
    ext i j
    rw [lhs, rhs]
    split
    · exact h i j (by assumption)
    · rfl

end Lift

end
end PhasePrices.Splitting
