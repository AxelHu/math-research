module
public import CommutingLifts.Polar
public import CommutingLifts.BlockProduct
public import CommutingLifts.Families

/-!
# A cyclic formula for the carry
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Tensor

/-- The fundamental identity is directional. No commutation or
derivative equations are used here. -/
theorem cyclic [CharP K 2] (A B X : Matrix I I K) :
    g A (B * X) + g B (X * A) =
      g (A * B) X + trace (carry A B * sqEntries X) := by
  unfold g
  rw [L_mul,L_mul,P_mul,P_mul,carry_factor,R_mul,Q_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,trace_add]
  rw [trace_mul_cycle' (R B) (L X) (L A),
    trace_mul_cycle' (Q B) (sqEntries X) (P A),
    trace_mul_cycle' (Q B) (P X) (L A)]
  simp only [← Matrix.mul_assoc]
  ring

theorem unpolarized [CharP K 2] {A B : Matrix I I K} (h : Commute A B)
    (X : Matrix I I K) :
    trace (defect A B * sqEntries X) =
    g A (B * X) + g A (X * B) + (g B (A * X) + g B (X * A)) := by
  calc
    _ = (g (A * B) X + trace (carry A B * sqEntries X)) +
        (g (B * A) X + trace (carry B A * sqEntries X)) := by
          rw [defect,Matrix.add_mul,trace_add,h.eq,add_add_add_comm,
            CharTwo.add_self_eq_zero,zero_add]
    _ = _ := by rw [← cyclic,← cyclic]; ac_rfl

end Tensor

end
end CommutingLifts
