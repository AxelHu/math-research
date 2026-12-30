module
public import CommutingLifts.Endpoint

/-!
# Additivity defect in the lifted variable
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

lemma dir_id (X : Matrix I I K) :
    dir (1 : Matrix I I (WTwo 2 K)) X = 0 := by
  have h := dir_mul (1 : Matrix I I (WTwo 2 K)) 1 X
  rwa [mul_one,map_one,one_mul,mul_one,CharTwo.add_self_eq_zero] at h

private lemma polar_add (A B Y : Matrix I I (WTwo 2 K)) :
    dir (A+B) (first Y) = dir A (first Y) + dir B (first Y) +
      q (first Y * first A) (first Y * first B) +
      q (first A * first Y) (first B * first Y) +
      trace (first A * first Y * (first B * first Y)) := by
  have h := second_add (trace (A*Y)) (trace (B*Y))
  rw [← trace_add,← Matrix.add_mul,exchange,exchange,exchange,residue_trace,
    residue_trace,map_add,dir_polar,Matrix.add_mul,e_add,q_swap,map_mul,map_mul] at h
  rw [← add_left_inj (dir Y (first A) + dir Y (first B) +
    (q (first Y * first A) (first Y * first B) + q (first A * first Y) (first B * first Y))),
    ← add_left_inj (e (first A * first Y) + e (first B * first Y) +
    (trace (first A * first Y) * trace (first B * first Y) +
     trace (first A * first Y * (first B * first Y)))),h]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem dir_add (A B : Matrix I I (WTwo 2 K)) (X : Matrix I I K) :
    dir (A+B) X = dir A X + dir B X +
      q (X * first A) (X * first B) + q (first A * X) (first B * X) +
      trace (first A * X * (first B * X)) := by
  let lift := fun x : K => (TruncatedWittVector.mk 2 (fun _ => x) : WTwo 2 K)
  have h : first (X.map lift) = X := by ext; rfl
  simpa only [h] using polar_add A B (X.map lift)

lemma dir_one_add (H : Matrix I I (WTwo 2 K)) (X : Matrix I I K) :
    dir (1+H) X = dir H X + trace (X * X * first H) + q X (bracket (first H) X) := by
  rw [dir_add,dir_id,zero_add,map_one,mul_one,one_mul,bracket,q_add_right,
    ← mul_assoc,trace_mul_cycle X (first H) X]
  ac_rfl

end WittCoordinates

end
end CommutingLifts
