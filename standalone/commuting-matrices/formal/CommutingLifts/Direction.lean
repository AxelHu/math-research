module
public import CommutingLifts.TracePolar

/-!
# The directional correction and its product law
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

/-- The second coordinate of a product of Witt matrices. -/
def prod₂ (A U B V : Matrix I I K) :=
  sqEntries A * V + U * sqEntries B + carry A B

/-- Correct the tensor form by the second Witt coordinate. -/
def d (A U D : Matrix I I K) := g A D + trace (U * sqEntries D)

theorem d_mul (A U B V X : Matrix I I K) :
    d (A*B) (prod₂ A U B V) X = d A U (B*X) + d B V (X*A) := by
  unfold d prod₂
  simp only [Matrix.add_mul,trace_add,sq_mul]
  rw [add_add_add_comm (g A (B*X)),cyclic]
  simp only [← mul_assoc]
  rw [trace_mul_cycle V (sqEntries X) (sqEntries A)]
  ring

lemma d_polar (A U D E : Matrix I I K) :
    d A U (D+E) = d A U D + d A U E + (q (A*D) (A*E) + q (D*A) (E*A)) := by
  have hs : sqEntries (D+E) = sqEntries D + sqEntries E := by
    rw [sq_map,Matrix.map_add _ (map_add _),← sq_map,← sq_map]
  simp only [d,polar,hs,Matrix.mul_add,trace_add]
  ring

/-- Right conjugation on the test matrix. -/
def act (G : (Matrix I I K)ˣ) (D : Matrix I I K) := (G⁻¹).val * D * G.val

def r (G : (Matrix I I K)ˣ) (U D : Matrix I I K) := d G.val U ((G⁻¹).val * D)

theorem crossed (G H : (Matrix I I K)ˣ) (U V X : Matrix I I K) :
    r (G*H) (prod₂ G U H V) X = r G U X + r H V (act G X) := by
  unfold r act
  rw [Units.val_mul,d_mul,mul_inv_rev,Units.val_mul]
  simp only [mul_assoc,Units.mul_inv_cancel_left]

theorem r_polar (G : (Matrix I I K)ˣ) (U X Y : Matrix I I K) :
    r G U (X+Y) = r G U X + r G U Y + (q X Y + q (act G X) (act G Y)) := by
  unfold r act
  rw [mul_add,d_polar,Units.mul_inv_cancel_left,Units.mul_inv_cancel_left]

theorem r_kernel (Y X : Matrix I I K) :
    r 1 (sqEntries Y) X = (trace (Y * X)) ^ 2 := by
  have hQ : Q (1 : Matrix I I K) = 0 := by
    ext p i
    have h : p.val.1 < p.val.2 := Sign.mem_lt.mp p.property
    simp only [Q,of_apply,Matrix.one_apply,Matrix.zero_apply]
    split
    · rename_i e
      rw [ite_eq_right (by exact ne_of_gt (e ▸ h)),mul_zero]
    · exact zero_mul _
  have hR : R (1 : Matrix I I K) = 0 := by
    ext p j
    have hp : p.val.1 < p.val.2 := Sign.mem_lt.mp p.property
    have hj : j.val.1 < j.val.2 := Sign.mem_lt.mp j.property
    simp only [R,of_apply,Matrix.one_apply,Matrix.zero_apply]
    split
    · rename_i e
      rw [ite_eq_right (ne_of_lt (lt_trans hp (e.symm ▸ hj))),mul_zero]
    · exact zero_mul _
  simp only [r,d,g,inv_one,Units.val_one,one_mul,hR,hQ,Matrix.zero_mul,add_zero,trace_zero,
    zero_add,← sq_mul,sq_trace,frobenius_def]

end Multiplier

end
end CommutingLifts
