module
public import CommutingLifts.Order

/-!
# Order estimates for nonuniform matrix entries
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- Requiring each individual path of length two to be in the ideal
is stronger than requiring the matrix product there. Both orders arise. -/
def Paths (J : Ideal K) (Y X : Matrix I I K) : Prop :=
  ∀ i j k, Y i j * X j k ∈ J

omit [CharP K 2] [LinearOrder I] in
lemma Paths.product {J : Ideal K} {Y X : Matrix I I K} (h : Paths J Y X) :
    Within J (Y * X) := fun i k => J.sum_mem fun j _ => h i j k

omit [CharP K 2] in
private lemma contraction {J : Ideal K} (hj : J * J = ⊥)
    {Y X : Matrix I I K} (h : Paths J Y X) :
    g Y X = 0 := by
  have hz (i j k l m n : I) : Y i j * Y l m * (X j k * X m n) = 0 := by
    have hw := Ideal.mul_mem_mul (h i j k) (h l m n)
    rw [hj] at hw
    rw [mul_mul_mul_comm]
    exact hw
  rw [g,trace_add]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,L,mix,R,Q,P,of_apply,
    mul_add,hz,add_zero,Finset.sum_const_zero]

omit [CharP K 2] in
/-- The mixed pair may have a displacement outside the square-zero ideal
as long as every two-step path from the dual test reaches that ideal. -/
theorem contraction_vanish {J : Ideal K} (hj : J * J = ⊥)
    {Y : Matrix I I (WTwo 2 K)} {X : Matrix I I K} (h : Paths J (first Y) X)
    (h₂ : ∀ i j, snd Y i j * X j i ^ 2 = 0) :
    dir Y X = 0 := by
  rw [dir,d,contraction hj h,zero_add]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,sqEntries,of_apply,h₂,Finset.sum_const_zero]

omit [CharP K 2] in
private lemma vanish_error {J : Ideal K} (hj : J * J = ⊥)
    {A a b : Matrix I I (WTwo 2 K)}
    (hx : Within J (bracket (first A) (first b)))
    (hy : Within J (bracket (first A) (first a) * first b))
    (hz : Within J (first b * bracket (first A) (first a)))
    (hd : dir b (bracket (first A) (first a)) = 0) :
    obstructionError A a b = 0 := by
  have ht := (hy.mul hy).eq_zero hj
  have hv := ((hx.right (first a)).mul hz).eq_zero hj
  have hc (U V W B : Matrix I I K) : trace (U * V * W * B) = trace (V * W * (B * U)) := by
    rw [mul_assoc U V W,mul_assoc U,trace_mul_comm U,mul_assoc]
  unfold obstructionError
  dsimp only [side,e]
  rw [dir,d_vanish hj hx,hd,q_vanish hj (hx.left _) hy,q_vanish hj hz (hx.right _),
    q_vanish hj hy hy,ht,hc,hv,trace_zero]
  simp

/-- The commutator calculation in a quotient with a square-zero middle
ideal. The path hypotheses allow unequal entry bounds. -/
theorem commutator_paths {J : Ideal K} (hj : J * J = ⊥)
    {A a b : Matrix I I (WTwo 2 K)}
    (hb : Within J (bracket (first A) (first b)))
    (hr : Within J (bracket (first A) (first a) * first b))
    (hl : Paths J (first b) (bracket (first A) (first a)))
    (h₂ : ∀ i j, snd b i j * bracket (first A) (first a) j i ^ 2 = 0) :
    second (trace (A * (a*b - b*a))) =
      endpoint A (first a * first b) + endpoint A (first b * first a) +
      trace (bracket (first A) (first a) * first A * first b * first a * first b) := by
  rw [commutator,vanish_error hj hb hr hl.product (contraction_vanish hj hl h₂),add_zero]

theorem commutator_middle {J : Ideal K} (hj : J * J = ⊥)
    {A a b : Matrix I I (WTwo 2 K)}
    (ha : Within J (bracket (first A) (first a)))
    (hb : Within J (bracket (first A) (first b))) :
    second (trace (A * (a*b - b*a))) =
      endpoint A (first a * first b) + endpoint A (first b * first a) +
      trace (bracket (first A) (first a) * first A * first b * first a * first b) := by
  rw [commutator,vanish_error hj hb (ha.right _) (ha.left _) (d_vanish hj ha _ _),add_zero]

theorem endpoint_middle {J : Ideal K} (hj : J * J = ⊥)
    {A : Matrix I I (WTwo 2 K)} {C D : Matrix I I K}
    (hc : Within J (bracket (first A) C)) (hd : Within J (bracket (first A) D)) :
    endpoint A (C+D) = endpoint A C + endpoint A D +
      trace (bracket (first A) C * first A * D) := by
  rw [endpoint_polar,q_vanish hj hd hc,add_zero]

end WittCoordinates

end
end CommutingLifts
