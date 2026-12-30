module
public import CommutingLifts.OrthogonalJetsSelector
public import CommutingLifts.OrthogonalJetsHomotopy
public import Mathlib.Tactic.Ring

/-!
# Selecting the torus multidegree and comparing an elementary exchange
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Weights

variable {ι : Type*}

/-- An additive test for a determinant-one torus. The shift by the indicator
encodes a minuscule character. -/
theorem multidegree [Fintype ι] (u : ι → ℤ) (I : Finset ι) (m : ℤ)
    (hs : ∑ j, u j = (Fintype.card ι : ℤ) * m + I.card)
    (ht : ∀ i j, u i - (if i ∈ I then 1 else 0) =
      u j - (if j ∈ I then 1 else 0)) (i : ι) :
    u i = m + (if i ∈ I then 1 else 0) := by
  have he : ∑ j, (u j - (if j ∈ I then (1 : ℤ) else 0)) =
      ∑ _j : ι, (u i - (if i ∈ I then 1 else 0)) :=
    sum_congr rfl fun j _ => ht j i
  have hI : ∑ j, (if j ∈ I then (1 : ℤ) else 0) = I.card := by
    simp
  rw [sum_sub_distrib, hs, hI, add_sub_cancel_right, sum_const, card_univ,
    nsmul_eq_mul] at he
  have hn : (Fintype.card ι : ℤ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  exact (sub_eq_iff_eq_add.mp (mul_left_cancel₀ hn he.symm))

/-- The bidegree selected by one nonconstant character lies in the balanced
range simultaneously for each endpoint and their sum. -/
theorem balanced (a b : ι → ℤ) (I : Finset ι) (m d : ℤ)
    (ha : ∀ j, a j = m + (if j ∈ I then 1 else 0))
    (hb : ∀ j, b j = d) (i j : ι) :
    a i ≤ a j+1 ∧ b i ≤ b j+1 ∧ a i+b i ≤ a j+b j+1 := by
  rw [ha, ha, hb, hb]
  split_ifs <;> omega

/-- For the two endpoint character formula the gain on separating two
larger labels factors as two rectangular characters (Jacobi--Trudi form). -/
theorem exchange {R : Type*} [CommRing R] (u₀ u₁ u₂ v₀ v₁ v₂ : R) :
    (u₂*v₁-u₁*v₀)*(u₁*v₂-u₀*v₁) -
        (u₁*v₁-u₀*v₀)*(u₂*v₂-u₁*v₁) =
      (u₁^2-u₀*u₂)*(v₁^2-v₀*v₂) := by
  ring

end Weights

end OrthogonalJets

end
end CommutingLifts
