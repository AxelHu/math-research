import PencilComponents.Coordinates
import Mathlib.Tactic.LinearCombination

/-! The seven normalized coefficients of a squared cubic, together
with their degree-three consequences. The equations make sense over
any commutative base. -/
namespace PencilComponents.Cubic

structure Relations {R : Type*} [CommRing R] (a b c d : R) : Prop where
  aa : a * a = 0
  ab : a * b = 0
  bb : b * b = -(2 * a * c)
  bc : b * c = -(a * d)
  cc : c * c = -(2 * b * d)
  cd : c * d = 0
  dd : d * d = 0

namespace Relations
variable {R : Type*} [CommRing R] {a b c d : R}
variable (h : Relations a b c d)
include h

theorem ac_zero :
    a*c*a = 0 ∧ a*c*b = 0 ∧ a*c*c = 0 ∧ a*c*d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c * h.aa
  · linear_combination c * h.ab
  · linear_combination a * h.cc - 2*d * h.ab
  · linear_combination a * h.cd

theorem ad_zero :
    a*d*a = 0 ∧ a*d*b = 0 ∧ a*d*c = 0 ∧ a*d*d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination d * h.aa
  · linear_combination d * h.ab
  · linear_combination a * h.cd
  · linear_combination a * h.dd

theorem bd_zero :
    b*d*a = 0 ∧ b*d*b = 0 ∧ b*d*c = 0 ∧ b*d*d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination d * h.ab
  · linear_combination d * h.bb - 2*a * h.cd
  · linear_combination b * h.cd
  · linear_combination b * h.dd

end Relations
namespace Model
variable (K : Type*) [CommRing K]

def A : Model K := ![0,1,0,0,0,0,0,0]
def B : Model K := ![0,0,1,0,0,0,0,0]
def C : Model K := ![0,0,0,1,0,0,0,0]
def D : Model K := ![0,0,0,0,1,0,0,0]

@[simp] theorem coord_neg (v : Model K) (i : Fin 8) :
    coord (-v) i = -coord v i := rfl

@[simp] theorem coord_one (i : Fin 8) :
    coord (1 : Model K) i = ![(1 : K),0,0,0,0,0,0,0] i := rfl

set_option maxHeartbeats 1200000 in
theorem satisfies : Relations (A K) (B K) (C K) (D K) := by
  constructor <;> (try simp only [two_mul, add_mul]) <;>
    simp only [mult] <;> ext i <;> fin_cases i <;>
    simp [coord_neg, coord_add, coord_zero] <;>
    simp [times, A, B, C, D, coord] <;> ring

variable {K}

theorem expand (v : Model K) :
    v = (coord v 0) • (1 : Model K) + (coord v 1) • A K +
      (coord v 2) • B K + (coord v 3) • C K + (coord v 4) • D K +
      (coord v 5) • (A K * C K) + (coord v 6) • (A K * D K) +
      (coord v 7) • (B K * D K) := by
  ext i
  simp only [coord_add, coord_smul, coord_one, mult]
  fin_cases i <;> simp [times, A, B, C, D, coord]

end Model
end PencilComponents.Cubic
