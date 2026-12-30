module
public import CommutingLifts.TriangleTerms

/-!
# Tensor trace identity over a square-zero error ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Tensor WittCoordinates
variable {I R : Type*} [CommRing R] [CharP R 2] [Fintype I] [LinearOrder I]

private lemma join_q {J : Ideal R} (hj : J*J = ⊥) {X Y Z : Matrix I I R}
    (hyz : Within J (Y+Z)) (hzx : Within J (Z+X)) (hxy : Within J (X+Y)) :
    q (Y+Z) Y + q (Z+X) Z + q (X+Y) X = 0 := by
  have hm (A B : Matrix I I R) (ha : Within J A) (hb : Within J (B+X)) :
      q A B = q A X := by
    have hh := q_vanish hj ha hb
    rw [q_add_right] at hh
    exact CharTwo.add_eq_zero.mp hh
  rw [hm _ _ hyz (by rw [add_comm]; exact hxy),hm _ _ hzx hzx,← q_add_left,← q_add_left]
  have h : Y+Z+(Z+X)+(X+Y) = 0 := by
    rw [show Y+Z+(Z+X)+(X+Y) = Y+Y+(Z+Z)+(X+X) by abel]
    simp [matrix_twice]
  rw [h,q_zero_left]

omit [CharP R 2] [LinearOrder I] in
private lemma inside {J : Ideal R} {A B C Y Z : Matrix I I R}
    (ca : Commute C A) (h : Within J (incidence B C Y Z)) :
    Within J (flow C A Y + flow A B Z) := by
  have hi : Within J (bracket A (incidence B C Y Z)) := (h.left A).add (h.right A)
  rw [flow_flip ca]
  have hw : bracket A (incidence B C Y Z) = flow A C Y + flow A B Z := by
    simp only [flow,incidence,bracket,Matrix.add_mul,Matrix.mul_add]
    ac_rfl
  rwa [← hw]

omit [CharP R 2] [LinearOrder I] in
private lemma erase {J : Ideal R} (hj : J*J = ⊥) {A B C X Y Z : Matrix I I R}
    (he : Within J (incidence A B X Y)) (hf : Within J (incidence B C Y Z)) :
    hidden A B C X Y Z = 0 := by
  rw [hidden,(((he.right C).right A).mul hf).eq_zero hj,trace_zero]

private lemma vertex_sum {J : Ideal R} (hj : J*J = ⊥) {A B C Y Z : Matrix I I R}
    (ca : Commute C A) (hs : Within J (incidence B C Y Z)) :
    trace (C*bracket A Y*A*bracket C Y) +
    (corner A (bracket C Y) + corner A (bracket B Z)) =
      localTrace A B C Y Z + q (flow C A Y + flow A B Z) (flow C A Y) := by
  rw [corner_sum hj hs A,localTrace,flow_flip ca,add_assoc]
  have he : bracket A (bracket C Y + bracket B Z) = flow A C Y + flow A B Z := by
    simp only [flow,bracket,Matrix.mul_add,Matrix.add_mul]
    ac_rfl
  rw [he]
  rfl

/-- The ordinary trace obstruction no longer vanishes on arbitrary
first variations over a nonreduced base. This identity computes it when
each of the three linearized equations has entries in J. -/
theorem weighted_trace {J : Ideal R} (hj : J*J = ⊥)
    {A B C X Y Z : Matrix I I R} (ab : Commute A B)
    (bc : Commute B C) (ca : Commute C A)
    (ha : Within J (cross B C Y Z)) (hb : Within J (cross C A Z X))
    (hc : Within J (cross A B X Y)) :
    pair (obstruction (A,B,C)) (sqTriple (X,Y,Z)) =
      pair (left (A*B*C) (X,Y,Z)) (deriv (A,B,C) (X,Y,Z)) := by
  rw [← incidence_eq] at ha hb hc
  have hp := collect ab bc ca X Y Z
  rw [erase hj hc ha,erase hj ha hb,erase hj hb hc,add_zero,add_zero,add_zero] at hp
  have hq := join_q hj (inside ca ha) (inside ab hb) (inside bc hc)
  rw [← hp,← add_zero (_ + localTrace C A B X Y),← hq]
  rw [add_add_add_comm _ (localTrace C A B X Y),
    add_add_add_comm (localTrace A B C Y Z),
    ← vertex_sum hj ca ha,← vertex_sum hj ab hb,← vertex_sum hj bc hc]
  simp only [pair,obstruction,sqTriple,edge_split bc,edge_split ca,edge_split ab]
  abel

end Jets

end
end CommutingLifts
