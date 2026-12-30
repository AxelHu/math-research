module
public import CommutingLifts.DirectionAdd
public import CommutingLifts.Conjugation

/-!
# The displacement character before truncation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- The correction defined without a stabilizer condition. -/
def xi (G : (Matrix I I (WTwo 2 K))ˣ) (X : Matrix I I K) :=
  r (reduce G) (snd G.val) X + q X (move (reduce G) X)

private lemma r_displaced (G H : (Matrix I I K)ˣ) (U X : Matrix I I K) :
    r H U (act G X) = r H U X + r H U (move G X) +
      q X (move G X) + q (act H X) (act H (move G X)) := by
  have he : act G X = X + move G X := by
    rw [move,add_comm (act G X),← add_assoc,matrix_twice,zero_add]
  have h := r_polar H U X (move G X)
  rw [← he] at h
  rw [h]
  ac_rfl

theorem xi_mul (G H : (Matrix I I (WTwo 2 K))ˣ) (X : Matrix I I K) :
    xi (G*H) X = xi G X + xi H X +
      r (reduce H) (snd H.val) (move (reduce G) X) +
      q (move (reduce H) X) (act (reduce H) (move (reduce G) X)) := by
  unfold xi
  rw [map_mul,Units.val_mul,snd_mul,move_prod]
  change r (reduce G * reduce H)
    (prod₂ (reduce G).val (snd G.val) (reduce H).val (snd H.val)) X + _ = _
  rw [crossed,r_displaced]
  simp only [move,q_add_left,q_add_right]
  ring

theorem xi_kernel (G : (Matrix I I (WTwo 2 K))ˣ) (Y : Matrix I I (WTwo 2 K))
    (hg : G.val = deep Y) (X : Matrix I I K) :
    xi G X = (trace (first Y * X)) ^ 2 := by
  have hu : reduce G = 1 := by
    apply Units.ext
    change first G.val = 1
    rw [hg,kernel_first]
  rw [xi,hu,move_one,q_zero_right,add_zero,hg,kernel_val,r_kernel]
  rfl

/-- For an element `1 + H` the difference between the transformed and
original argument is a left multiple of the increment. -/
def increment (G : (Matrix I I K)ˣ) (H X : Matrix I I K) :=
  (G⁻¹).val * (H * X)

private lemma expand_inverse (G : (Matrix I I K)ˣ) (H X : Matrix I I K)
    (hg : G.val = 1+H) :
    (G⁻¹).val * X = X + increment G H X := by
  have h : G.val * ((G⁻¹).val * X) = G.val * (X + increment G H X) := by
    rw [Units.mul_inv_cancel_left,mul_add,increment,Units.mul_inv_cancel_left,hg,
      add_mul,one_mul,add_assoc,matrix_twice,add_zero]
  simpa only [Units.inv_mul_cancel_left] using congrArg ((G⁻¹).val * ·) h

private lemma increment_act (G : (Matrix I I K)ˣ) (H X : Matrix I I K)
    (hg : G.val = 1+H) :
    increment G H X * G.val = X*H + move G X := by
  rw [move,act,expand_inverse G H X hg,add_mul]
  rw [show X * G.val = X + X*H by rw [hg,mul_add,mul_one]]
  rw [add_comm (X + X*H),add_assoc (increment G H X * G.val),add_comm X (X*H),
    add_assoc (X*H),matrix_twice,add_zero,add_comm (increment G H X * G.val),← add_assoc,matrix_twice,zero_add]

/-- The exact expansion. The first trace is the linear term and the
next two terms determine the quadratic coefficient. -/
theorem xi_expand (G : (Matrix I I (WTwo 2 K))ˣ) (H : Matrix I I (WTwo 2 K))
    (hg : G.val = 1 + H) (X : Matrix I I K) :
    xi G X = trace (X * X * first H) + dir H X +
      q (X * first H) (move (reduce G) X) +
      dir G.val (increment (reduce G) (first H) X) := by
  have hr : (reduce G).val = 1 + first H := by
    change first G.val = 1 + first H
    rw [hg,map_add,map_one]
  have hl : (reduce G).val * increment (reduce G) (first H) X = first H * X :=
    Units.mul_inv_cancel_left _ _
  have hp : (reduce G).val * X = X + first H * X := by
    rw [hr,add_mul,one_mul]
  have hs : X * (reduce G).val = X + X * first H := by
    rw [hr,mul_add,mul_one]
  have hd : d (reduce G).val (snd G.val) X =
      dir H X + trace (X * X * first H) + q X (bracket (first H) X) := by
    change dir G.val X = _
    rw [hg,dir_one_add]
  rw [xi,r,expand_inverse _ _ _ hr,d_polar,hd,hl,increment_act _ _ _ hr,hp,hs]
  show _ = _ + d (reduce G).val (snd G.val) _
  have he := e_cycle X (first H)
  unfold e at he
  simp only [bracket,q_add_left,q_add_right,he]
  ring_nf
  simp [CharTwo.two_eq_zero]

end WittCoordinates

end
end CommutingLifts
