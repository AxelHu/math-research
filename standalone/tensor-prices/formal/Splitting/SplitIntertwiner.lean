module
public import Mathlib.Tactic.Abel
public import Splitting.BasisPair

/-!
# Intertwiners of split rectangular blocks admit exact lifts
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

namespace Reduction

variable (ρ : Reduction R k)

theorem lift_zero : ∃ f : k → R, (∀ x, ρ.π (f x) = x) ∧ f 0 = 0 := by
  classical
  choose f hf using ρ.onto
  refine ⟨fun x => if x = 0 then 0 else f x, ?_, by simp⟩
  intro x
  by_cases hx : x = 0 <;> simp [hx,hf]

theorem lift_matrix (X : Matrix I J k) : ∃ A : Matrix I J R, A.map ρ.π = X := by
  obtain ⟨f,hf,_⟩ := ρ.lift_zero
  exact ⟨X.map f, by ext i j; simp [hf]⟩

end Reduction

variable [Fintype I] [Fintype J]

/-- A split matrix admits a generalized inverse `U` with `A * U * A = A`.
Only the generalized inverse identities and surjectivity are used here. -/
theorem split_intertwiner (ρ : Reduction R k)
    {A : Matrix I I R} {B : Matrix J J R}
    (ha : ∃ U : Matrix I I R, A * U * A = A)
    (hb : ∃ V : Matrix J J R, B * V * B = B)
    (X Y : Matrix I J k) (he : A.map ρ.π * X = Y * B.map ρ.π) :
    ∃ F G : Matrix I J R, F.map ρ.π = X ∧ G.map ρ.π = Y ∧ A * F = G * B := by
  obtain ⟨U,hU⟩ := ha
  obtain ⟨V,hV⟩ := hb
  obtain ⟨C,hC⟩ := ρ.lift_matrix X
  obtain ⟨D,hD⟩ := ρ.lift_matrix Y
  let E := A * C - D * B
  let H := E - A * U * E
  have hE : E.map ρ.π = 0 := by
    unfold E
    rw [Matrix.map_sub _ (map_sub ρ.π), Matrix.map_mul, Matrix.map_mul, hC, hD, he, sub_self]
  have hH : H.map ρ.π = 0 := by
    unfold H
    rw [Matrix.map_sub _ (map_sub ρ.π), Matrix.map_mul, hE, Matrix.mul_zero, sub_self]
  have hfac : H = (A * U * D - D) * B := by
    unfold H E
    rw [Matrix.mul_sub, ← Matrix.mul_assoc _ A C, hU, Matrix.sub_mul,
        ← Matrix.mul_assoc _ D B]
    abel
  have hv : H * V * B = H := by
    rw [hfac, Matrix.mul_assoc _ B V, Matrix.mul_assoc, hV]
  refine ⟨C - U * E, D + H * V, ?_, ?_, ?_⟩
  · rw [Matrix.map_sub _ (map_sub ρ.π), Matrix.map_mul, hE, Matrix.mul_zero, sub_zero, hC]
  · rw [Matrix.map_add _ (map_add ρ.π), Matrix.map_mul, hH, Matrix.zero_mul, add_zero, hD]
  · rw [Matrix.mul_sub, Matrix.add_mul, hv, ← Matrix.mul_assoc A U E]
    unfold H E
    abel

end Lift

end
end PhasePrices.Splitting
