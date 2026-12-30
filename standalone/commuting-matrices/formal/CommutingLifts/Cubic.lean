module
public import CommutingLifts.Displacement

/-!
# Dropping the cubic terms at the critical precision
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

variable {J M : Ideal K} {U V : Type*}

omit [CharP K 2] in
lemma Within.weaken {X : Matrix U V K} (hx : Within J X) (h : J ≤ M) :
    Within M X := fun i j => h (hx i j)

omit [CharP K 2] in
lemma Within.reverse {N : Ideal K} {X : Matrix U V K} (hx : Within (J * N) X) :
    Within (N * J) X := by rwa [mul_comm]

omit [CharP K 2] in
lemma q_mixed {X Y : Matrix I I K} (hx : Within J X) (hy : Within M Y)
    (hj : J*M = ⊥) : q X Y = 0 := by
  rw [q,(hx.mixBlock hy).eq_zero hj,trace_zero]

omit [CharP K 2] in
lemma d_mixed (h : J * (J*M) = ⊥)
    {H : Matrix I I (WTwo 2 K)} (hh : Within J (first H))
    (hs : Within (J*J) (snd H)) {X : Matrix I I K} (hx : Within M X) :
    dir H X = 0 := by
  have hz : J * J * M = ⊥ := by rwa [mul_assoc]
  have ht : J * J * (M*M) = ⊥ := by
    rw [← mul_assoc,hz,Ideal.bot_mul]
  rw [dir,d,g,(hh.rBlock.mul hx.exterior).eq_zero ht,(hh.qBlock.mul hx.pBlock).eq_zero ht,
    (hs.mul hx.squares).eq_zero ht]
  simp

lemma dir_constant (h : J * (J*M) = ⊥)
    {H : Matrix I I (WTwo 2 K)} (hh : Within J (first H))
    (hs : Within (J*J) (snd H)) {X : Matrix I I K} (hx : Within M X) (T : Matrix I I K) :
    dir H (T+X) = dir H T := by
  rw [dir_polar,d_mixed h hh hs hx,
    q_mixed (hh.right _) (hh.mul hx) h,q_mixed (hh.left _) (hx.mul hh).reverse h]
  simp

lemma dir_leading (h : J * (J*M) = ⊥)
    {H D : Matrix I I (WTwo 2 K)} (hh : Within J (first H))
    (hd : Within (J*M) (first D)) (hs : snd D = 0) (X : Matrix I I K) :
    dir (H+D) X = dir H X := by
  have hz : (J*M) * (J*M) = ⊥ := by
    rw [mul_comm J M,mul_assoc M J, mul_comm M J,h,Ideal.mul_bot]
  have hv : dir D X = 0 := by rw [dir,hs,d_vanish_left hz hd]
  rw [dir_add,hv,q_mixed (hh.left _) (hd.left _) h,q_mixed (hh.right _) (hd.right _) h,
    ((hh.right X).mul (hd.right X)).eq_zero h,trace_zero]
  simp

private lemma cubic (h : J * (J*M) = ⊥) (hj : J ≤ M)
    {H D : Matrix I I (WTwo 2 K)} (hh : Within J (first H))
    (hs : Within (J*J) (snd H))
    (hd : Within (J*M) (first D)) (hu : snd D = 0)
    {B : Matrix I I K} (hb : Within J B) :
    dir (1+(H+D)) B = 0 := by
  have hf : Within J (first (H+D)) := by
    rw [map_add]
    exact hh.add (hd.weaken Ideal.mul_le_left)
  have he := hb.weaken hj
  have hw := hf.weaken hj
  have hq : Within (J*M) (bracket (first (H+D)) B) :=
    (hf.mul he).add (hb.mul hw)
  rw [dir_one_add,dir_leading h hh hd hu,d_mixed h hh hs he,mul_assoc,
    (hb.mul (hb.mul hw)).eq_zero h,q_mixed hb hq h,trace_zero,add_zero,add_zero]

private lemma higher_move
    {G : (Matrix I I (WTwo 2 K))ˣ} {H D : Matrix I I (WTwo 2 K)}
    (hg : G.val = 1+(H+D)) (hh : Within J (first H))
    (hd : Within (J*M) (first D))
    {T X : Matrix I I K} (hx : Within M X) (hc : Commute T (first H)) :
    Within (J*M) (move (reduce G) (T+X)) := by
  have he : (reduce G).val = 1 + first (H+D) := by
    change first G.val = 1 + first (H+D)
    rw [hg,map_add,map_one]
  rw [move_shift _ _ _ he,map_add,mul_add (T+X),add_mul (first H),
    add_add_add_comm,add_mul T,mul_add (first H),add_add_add_comm (T * first H),
    hc.eq,matrix_twice,zero_add]
  exact (((hx.mul hh).reverse.add (hh.mul hx)).add ((hd.left _).add (hd.right _))).left _

/-- Under the leading commutation condition the sole possible correction
at the boundary is the direction evaluated on the leading data. -/
theorem xi_critical (h : J * (J*M) = ⊥) (hj : J ≤ M)
    {G : (Matrix I I (WTwo 2 K))ˣ} {H D : Matrix I I (WTwo 2 K)}
    (hg : G.val = 1+(H+D)) (hh : Within J (first H)) (hs : Within (J*J) (snd H))
    (hd : Within (J*M) (first D)) (hu : snd D = 0)
    {T X : Matrix I I K} (hx : Within M X) (hc : Commute T (first H)) :
    xi G (T+X) = trace ((T+X) * (T+X) * first (H+D)) + dir H T := by
  have hf : Within J (first (H+D)) := by
    rw [map_add]
    exact hh.add (hd.weaken Ideal.mul_le_left)
  have hb : Within J (increment (reduce G) (first (H+D)) (T+X)) :=
    (hf.right _).left _
  have he : dir G.val (increment (reduce G) (first (H+D)) (T+X)) = 0 := by
    rw [hg]
    exact cubic h hj hh hs hd hu hb
  rw [xi_expand _ _ hg,he,dir_leading h hh hd hu,dir_constant h hh hs hx,
    q_mixed (hf.left _) (higher_move hg hh hd hx hc) h,add_zero,add_zero]

end WittCoordinates

end
end CommutingLifts
