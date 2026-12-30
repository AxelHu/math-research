module
public import Splitting.GradedHead

/-!
# Simultaneously lifting the two type blocks on the leading diagonal
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

variable (P : System I R) (Q : System J R)

def shared (u v : ℕ) (i : I) (j : J) :=
  P.kind u v i ∧ Q.kind u v j ∧ P.h i = Q.h j

instance (u v : ℕ) (i : I) (j : J) : Decidable (shared P Q u v i j) := by
  unfold shared
  infer_instance

lemma shared_slot (i : I) (j : J) {u v : ℕ} (hs : shared P Q u v i j) :
    headSlot P Q i j := by
  unfold shared System.kind at hs
  unfold headSlot
  omega

variable [Fintype I] [Fintype J]

/-- The zero-drop matrices can be chosen with exact type restrictions
and the required integral compatibility at every exceptional entry. -/
theorem integral_head (ρ : Reduction R k) (hp : P.SplitSpecial) (hq : Q.SplitSpecial)
    (Z : Matrix I J k) (hz : Head P Q Z) (hcomm : commutes P Q ρ.π Z) :
    ∃ H : Matrix I J R, H.map ρ.π = Z ∧ Head P Q H ∧
      ∀ i j, exceptional P Q i j → defect P Q H H i j = 0 := by
  obtain ⟨F,G,hF,hG,hFG⟩ :=
    split_intertwiner ρ hp hq (diagonalPart P Q 0 2 Z) (diagonalPart P Q 3 5 Z) hcomm
  obtain ⟨f,hf,hf0⟩ := ρ.lift_zero
  let H := Matrix.of fun i j =>
    if shared P Q 0 2 i j then F i j
    else if shared P Q 3 5 i j then G i j
    else f (Z i j)
  have hh : Head P Q H := by
    intro i j hn
    simp only [H, Matrix.of_apply] at hn
    split at hn
    · exact shared_slot P Q _ _ (u := 0) (v := 2) (by assumption)
    split at hn
    · exact shared_slot P Q _ _ (u := 3) (v := 5) (by assumption)
    apply hz
    intro he
    exact hn (by rw [he,hf0])
  refine ⟨H, ?_, hh, ?_⟩
  · ext i j
    simp only [H, Matrix.map_apply, Matrix.of_apply]
    split
    · rename_i hs
      have ee := congrArg (fun X => X i j) hF
      unfold shared at hs
      simpa only [Matrix.map_apply, diagonalPart, Matrix.of_apply, hs, true_and, ↓reduceIte]
        using ee
    split
    · rename_i hs
      have ee := congrArg (fun X => X i j) hG
      unfold shared at hs
      simpa only [Matrix.map_apply, diagonalPart, Matrix.of_apply, hs, true_and, ↓reduceIte]
        using ee
    exact hf _
  · have hcomm' : commutes P Q (RingHom.id R) H := by
      unfold commutes
      change P.special * diagonalPart P Q 0 2 H = diagonalPart P Q 3 5 H * Q.special
      ext i j
      by_cases he : exceptional P Q i j
      · obtain ⟨hi,hj,h1⟩ := he
        calc
          _ = (P.special * F) i j := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            apply sum_congr rfl
            intro m _
            by_cases hm : P.special i m = 0
            · rw [hm, zero_mul, zero_mul]
            obtain ⟨_,h2,h3,_⟩ := P.special_ne hm
            have h4 : P.h m = Q.h j := by omega
            simp [diagonalPart, H, h2, hj, h4, shared]
          _ = (G * Q.special) i j := by rw [hFG]
          _ = _ := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            apply sum_congr rfl
            intro m _
            by_cases hm : Q.special m j = 0
            · rw [hm, mul_zero, mul_zero]
            obtain ⟨h2,_,h3,_⟩ := Q.special_ne hm
            have h4 : P.h i = Q.h m := by omega
            have h5 : ¬ P.kind 0 2 i := by unfold System.kind at *; omega
            simp [diagonalPart, H, hi, h2, h4, h5, shared]

      · rw [Matrix.mul_apply, Matrix.mul_apply]
        refine (sum_eq_zero ?_).trans (sum_eq_zero ?_).symm
        · intro m _
          by_cases hm : P.special i m = 0
          · rw [hm, zero_mul]
          obtain ⟨hi,_,h₁,_⟩ := P.special_ne hm
          simp only [diagonalPart, Matrix.of_apply]
          split
          · rename_i hs
            exact (he ⟨hi, hs.2.1, hs.2.2.symm.trans h₁⟩).elim
          · rw [mul_zero]
        · intro m _
          by_cases hm : Q.special m j = 0
          · rw [hm, mul_zero]
          obtain ⟨_,hj,h₁,_⟩ := Q.special_ne hm
          simp only [diagonalPart, Matrix.of_apply]
          split
          · rename_i hs
            exact (he ⟨hs.1,hj,by have := hs.2.2; omega⟩).elim
          · rw [zero_mul]
    intro i j hex
    have heq := (head_equation P Q _ H hh).mp hcomm' i j hex
    rw [defect, Matrix.sub_apply, sub_eq_zero]
    exact heq

end Lift

end
end PhasePrices.Splitting
