module
public import CommutingLifts.Replacement
public import CommutingLifts.TraceForest

/-!
# Comparing the two section factors before applying characters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

theorem right_kernel (T U X : Matrix I I K) (G : (Matrix I I K)ˣ) (Y A D : Matrix I I K)
    (hd : bracket T D = move G X) (ha : Commute T A) :
    w T U X G (prod₂ G Y 1 (sqEntries A)) D =
        w T U X G Y D + (trace (A * X))^2 := by
  have hr := crossed G 1 Y (sqEntries A) X
  rw [mul_one,Units.val_one,r_kernel] at hr
  unfold w
  rw [hr]
  have he : trace (A * act G X) = trace (A * X) := by
    apply CharTwo.add_eq_zero.mp
    rw [← trace_add,← Matrix.mul_add,← show bracket T D = act G X + X from hd,
      bracket,Matrix.mul_add,trace_add,← mul_assoc,← mul_assoc,
      trace_mul_cycle A D T,ha.eq,CharTwo.add_self_eq_zero]
  rw [he]
  ring

/-- The product of the chosen section differs from the section at GH by
a right kernel element 1 + 2A. We keep this equation in Witt coordinates. -/
theorem compare_raw {G H : (Matrix I I K)ˣ} {T U X Y V A B D E F : Matrix I I K}
    (hT : Chosen T U) (h : Central T U H V)
    (hd : bracket T D = move G X) (he : bracket T E = move H X)
    (hf : bracket T F = move (G*H) X)
    (ha : Commute T A)
    (hs : prod₂ G Y H V = prod₂ (G*H) B 1 (sqEntries A)) :
    let P := act H D
    let L := P + E + F
    exponentTerm T P E L F + exponentTerm (replaceT T) P E L F =
      w T U X G Y D + w T U X H V E + w T U X (G*H) B F +
      (trace (A * X)) ^ 2 + trace ((T*P)*(T*E)) + trace ((T*L)*(T*F)) := by
  dsimp only
  have hl : Commute T (act H D + E + F) := by
    have hb := composed_witness h.first hd he
    apply Network.of_bracket
    rw [add_comm (act H D),bracket,mul_add,add_mul,add_add_add_comm]
    exact sum_of_eq (hb.trans hf.symm)
  have hw := correction (Y := Y) hT h hd he hf
  rw [hs,right_kernel _ _ _ _ _ _ _ hf ha] at hw
  rw [factor_split hl]
  have heq : trace (T * bracket T (act H D) * E) =
      w T U X G Y D + w T U X H V E + w T U X (G*H) B F + (trace (A * X)) ^ 2 := by
    rw [add_assoc (w T U X G Y D + _),hw,← add_assoc (_ + _),
      CharTwo.add_self_eq_zero,zero_add]
  rw [heq]

end Multiplier

end
end CommutingLifts
