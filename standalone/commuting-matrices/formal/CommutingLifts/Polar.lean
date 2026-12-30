module
public import CommutingLifts.Mixed

/-!
# The vertex correction and the second coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Tensor

def q (U V : Matrix I I K) := trace (mix U V)

def e (U : Matrix I I K) := q U U

def g (A D : Matrix I I K) := trace (R A * L D + Q A * P D)

variable (A B D E : Matrix I I K)

lemma q_add_left : q (A + B) D = q A D + q B D := by
  have h : mix (A + B) D = mix A D + mix B D := by
    ext i j
    simp only [mix,Matrix.add_apply,of_apply]
    ring
  rw [q,h,trace_add]
  rfl

lemma q_add_right : q A (B + D) = q A B + q A D := by
  have h : mix A (B + D) = mix A B + mix A D := by
    ext i j
    simp only [mix,Matrix.add_apply,of_apply]
    ring
  rw [q,h,trace_add]
  rfl

@[simp] lemma q_zero_left : q 0 A = 0 := by
  simp [q,mix,Matrix.trace]

@[simp] lemma q_zero_right : q A 0 = 0 := by
  simp [q,mix,Matrix.trace]

lemma e_add : e (A+B) = e A + e B + (q A B + q B A) := by
  simp only [e,q_add_left,q_add_right]
  ac_rfl

lemma g_zero : g A 0 = 0 := by
  have hL : L (0 : Matrix I I K) = 0 := by ext; simp [L,mix]
  have hP : P (0 : Matrix I I K) = 0 := by ext; simp [P]
  simp [g,hL,hP]

variable [CharP K 2]

lemma e_cycle : e (A * B) = e (B * A) := by
  change trace (L (A * B)) = trace (L (B * A))
  rw [L_mul,L_mul,trace_mul_comm]

theorem polar : g A (D + E) =
    g A D + g A E + (q (A * D) (A * E) + q (D * A) (E * A)) := by
  unfold g q
  rw [mix_add,P_add,mix_left,mix_right,trace_mul_comm (mix D E) (L A)]
  simp only [Matrix.mul_add,trace_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

lemma g_add {A D E : Matrix I I K} (hd : Commute A D) (he : Commute A E) :
    g A (D + E) = g A D + g A E := by
  rw [polar,hd.eq,he.eq,CharTwo.add_self_eq_zero,add_zero]

end Tensor

end
end CommutingLifts
