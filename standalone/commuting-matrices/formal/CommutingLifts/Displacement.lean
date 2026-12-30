module
public import CommutingLifts.Paths

/-!
# The displacement character on matrices stabilizing a label modulo a square-zero ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- The subgroup on which the defect has quadratic order. -/
def near (J : Ideal K) (X : Matrix I I K) :
    Subgroup (Matrix I I (WTwo 2 K))ˣ where
  carrier := {G | Within J (move (reduce G) X)}
  one_mem' := by
    change Within J (move (reduce 1) X)
    rw [map_one,move_one]
    exact Within.zero
  mul_mem' {G H} hg hh := by
    change Within J (move (reduce G) X) at hg
    change Within J (move (reduce H) X) at hh
    change Within J (move (reduce (G*H)) X)
    rw [map_mul,move_prod]
    exact (hg.conj _).add hh
  inv_mem' {G} hg := by
    change Within J (move (reduce G) X) at hg
    change Within J (move (reduce G⁻¹) X)
    have ht := move_prod (reduce G) (reduce G)⁻¹ X
    rw [mul_inv_cancel,move_one] at ht
    have h : move (reduce G)⁻¹ X = act (reduce G)⁻¹ (move (reduce G) X) := by
      have hu := neg_eq_iff_add_eq_zero.mpr ht.symm
      have he (Z : Matrix I I K) : -Z = Z := neg_eq_iff_add_eq_zero.mpr (matrix_twice Z)
      exact hu.symm.trans (he _)
    rw [map_inv,h]
    exact hg.conj _

/-- A genuine character valued in the additive coefficient group.
Composing with a scalar character gives the required complex character. -/
def displacement (J : Ideal K) (hj : J * J = ⊥) (X : Matrix I I K) :
    near J X →* Multiplicative K where
  toFun G := Multiplicative.ofAdd (xi G.val X)
  map_one' := by
    have hx : xi (1 : (Matrix I I (WTwo 2 K))ˣ) X = 0 := by
      simpa [first] using xi_kernel 1 (0 : Matrix I I (WTwo 2 K)) (by simp [deep]) X
    exact congrArg Multiplicative.ofAdd hx
  map_mul' G H := by
    change Multiplicative.ofAdd (xi (G.val*H.val) X) =
      Multiplicative.ofAdd (xi G.val X + xi H.val X)
    have hg : Within J (move (reduce G.val) X) := G.property
    have hh : Within J (move (reduce H.val) X) := H.property
    rw [xi_mul,r_vanish hj hg,q_vanish hj hh (hg.conj _),add_zero,add_zero]

lemma move_shift (G : (Matrix I I K)ˣ) (H X : Matrix I I K) (hg : G.val = 1+H) :
    move G X = (G⁻¹).val * (X * H + H * X) := by
  have ht : X * G.val + G.val * X = X*H + H*X := by
    rw [hg,mul_add,add_mul,mul_one,one_mul,add_add_add_comm,matrix_twice,zero_add]
  rw [← ht,mul_add,Units.inv_mul_cancel_left,← mul_assoc,move,act]

theorem xi_truncated {J : Ideal K} (hj : J * J = ⊥)
    {G : (Matrix I I (WTwo 2 K))ˣ} {H : Matrix I I (WTwo 2 K)}
    (hg : G.val = 1+H) {X : Matrix I I K} (hl : Within J (first H * X))
    (hr : Within J (X * first H)) (hd : dir H X = 0) :
    xi G X = trace (X * X * first H) := by
  have he : (reduce G).val = 1 + first H := by
    change first G.val = 1 + first H
    rw [hg,map_add,map_one]
  have hq : Within J (move (reduce G) X) := by
    rw [move_shift _ _ _ he]
    exact (hr.add hl).left _
  have hi : dir G.val (increment (reduce G) (first H) X) = 0 :=
    d_vanish hj (hl.left _) _ _
  rw [xi_expand _ _ hg,hd,q_vanish hj hr hq,hi,add_zero,add_zero,add_zero]

theorem xi_middle {J : Ideal K} (hj : J * J = ⊥)
    {G : (Matrix I I (WTwo 2 K))ˣ} {H : Matrix I I (WTwo 2 K)}
    (hg : G.val = 1+H) (hh : Within J (first H)) (h₂ : snd H = 0) (X : Matrix I I K) :
    xi G X = trace (X * X * first H) := by
  apply xi_truncated hj hg (hh.right X) (hh.left X)
  rw [dir,h₂,d_vanish_left hj hh]

end WittCoordinates

end
end CommutingLifts
