module
public import CommutingLifts.Correction

/-!
# The same witnesses for the change of nilpotent part
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

/-- The change of nilpotent part on the equal-characteristic side. -/
def replaceT (T : Matrix I I K) := T + T*T

def replaceX (T X : Matrix I I K) := X + bracket T X

omit [LinearOrder I] in
theorem same_label {T C : Matrix I I K} (h : Commute T C) (X : Matrix I I K) :
    trace (replaceX T X * C) = trace (X * C) := by
  rw [replaceX,bracket,Matrix.add_mul,trace_add,Matrix.add_mul,trace_add,
    trace_mul_cycle T X C,← h.eq,mul_assoc X T C,trace_mul_comm X (T*C),
    CharTwo.add_self_eq_zero,add_zero]

omit [LinearOrder I] in
lemma bracket_twice (T X : Matrix I I K) : bracket T (bracket T X) = bracket (T*T) X := by
  simp only [bracket,Matrix.add_mul,Matrix.mul_add,mul_assoc]
  rw [add_assoc,← add_assoc (T * (X*T)),matrix_twice,zero_add]

theorem same_witness {T X D : Matrix I I K} {G : (Matrix I I K)ˣ}
    (hc : Commute T G.val) (h : bracket T D = move G X) :
    bracket (replaceT T) D = move G (replaceX T X) := by
  have he : bracket (replaceT T) D = bracket T D + bracket (T*T) D := by
    simp only [replaceT,bracket,add_mul,mul_add]
    ac_rfl
  rw [he,← bracket_twice,h,move,replaceX,move,act_add,act_bracket G X hc]
  simp only [bracket,Matrix.add_mul,Matrix.mul_add]
  ac_rfl

def exponentTerm (T P Q L D : Matrix I I K) :=
  trace (T*P*Q) + trace (T*L*D)

omit [LinearOrder I] in
theorem factor_split {T L : Matrix I I K} (hc : Commute T L) (P Q D : Matrix I I K) :
    exponentTerm T P Q L D + exponentTerm (replaceT T) P Q L D =
      trace (T * bracket T P * Q) + trace ((T*P)*(T*Q)) + trace ((T*L)*(T*D)) := by
  simp only [exponentTerm,replaceT,bracket,Matrix.mul_add,Matrix.add_mul,trace_add,← mul_assoc]
  rw [mul_assoc T L T,← hc.eq]
  simp only [← mul_assoc]
  ring_nf
  simp [CharTwo.two_eq_zero]

end Multiplier

end
end CommutingLifts
