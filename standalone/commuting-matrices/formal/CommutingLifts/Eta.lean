module
public import CommutingLifts.Conjugation

/-!
# Descent of the quadratic correction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

/-- A correction at a nilpotent matrix. The product formula uses no
nilpotence, so we retain an arbitrary second coordinate. -/
def eta (T U D : Matrix I I K) := d T U D + q (T*D) (bracket T D)

def Chosen (T U : Matrix I I K) : Prop :=
  ∀ D, bracket T D = 0 → d T U D = 0

omit [CharP K 2] in
lemma chosen_zero {T : Matrix I I K} (hR : R T = 0) (hQ : Q T = 0) : Chosen T 0 := by
  intro D _
  simp [d,g,hR,hQ]

theorem eta_polar (T U D E : Matrix I I K) :
    eta T U (D+E) =
      eta T U D + eta T U E + q (bracket T D) (bracket T E) +
        trace (T * bracket T E * D) := by
  rw [← q_bracket]
  simp only [eta,d_polar,bracket,Matrix.mul_add,Matrix.add_mul,q_add_left,q_add_right]
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [CharP K 2] in
lemma eta_zero (T U : Matrix I I K) : eta T U 0 = 0 := by
  have he : sqEntries (0 : Matrix I I K) = 0 := by ext; simp [sqEntries]
  simp [eta,d,g_zero,he]

lemma eta_eq {T U D E : Matrix I I K} (h : Chosen T U) (he : bracket T D = bracket T E) :
    eta T U D = eta T U E := by
  have hz : bracket T (D+E) = 0 := by
    rw [bracket,Matrix.mul_add,Matrix.add_mul,add_add_add_comm]
    exact sum_of_eq he
  have hy : eta T U (D+E) = 0 := by rw [eta,h _ hz,hz,q_zero_right,add_zero]
  have hs : D+E+E = D := by rw [add_assoc,matrix_twice,add_zero]
  have hx := eta_polar T U (D+E) E
  rw [hs,hy,← q_bracket,hz,q_zero_left,q_zero_left,q_zero_right] at hx
  simpa using hx

end Multiplier

end
end CommutingLifts
