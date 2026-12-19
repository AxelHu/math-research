import PencilComponents.Model
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Scalars and the eight coordinates of the cubic algebra. -/
namespace PencilComponents.Cubic.Model
variable {K : Type*} [CommRing K]

def scalars (K : Type*) [CommRing K] : K →+* Model K where
  toFun r := ![r,0,0,0,0,0,0,0]
  map_one' := rfl
  map_zero' := by
    ext i
    rw [coord_zero]
    fin_cases i <;> simp [coord]
  map_add' r s := by
    ext i
    fin_cases i <;> simp [coord_add] <;> simp [coord]
  map_mul' r s := by
    change _ = times _ _
    ext i
    fin_cases i <;> simp [times, coord]

instance : Algebra K (Model K) := (scalars K).toAlgebra

theorem mult (v w : Model K) : v * w = times v w := rfl

theorem scalar (r : K) : algebraMap K (Model K) r = ![r,0,0,0,0,0,0,0] := rfl

@[simp] theorem coord_smul (r : K) (v : Model K) (i : Fin 8) :
    coord (r • v) i = r * coord v i := by
  rw [Algebra.smul_def, mult, scalar]
  fin_cases i <;> simp [times, coord]

def coordinates (K : Type*) [CommRing K] : Model K ≃ₗ[K] (Fin 8 → K) where
  toFun := coord
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r v := funext (coord_smul r v)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dimension (K : Type*) [Field K] : Module.finrank K (Model K) = 8 := by
  rw [(coordinates K).finrank_eq, Module.finrank_pi]
  simp

end PencilComponents.Cubic.Model
