module
public import CommutingLifts.Xi
public import CommutingLifts.Commutator

/-!
# Matrix order estimates for the tensor corrections
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- Entrywise membership in an ideal. The two index types may differ. -/
def Within (J : Ideal K) {U V : Type*} (X : Matrix U V K) : Prop :=
  ∀ i j, X i j ∈ J

namespace Within

omit [CharP K 2]

variable {J M : Ideal K} {U V W : Type*}

lemma zero : Within J (0 : Matrix U V K) := fun _ _ => J.zero_mem

lemma add {X Y : Matrix U V K} (hx : Within J X) (hy : Within J Y) : Within J (X+Y) :=
  fun i j => J.add_mem (hx i j) (hy i j)

lemma right [Fintype V] {X : Matrix U V K} (hx : Within J X) (Y : Matrix V W K) :
    Within J (X * Y) := by
  intro i j
  exact J.sum_mem fun r _ => J.mul_mem_right _ (hx i r)

lemma left [Fintype V] {Y : Matrix V W K} (hy : Within J Y) (X : Matrix U V K) :
    Within J (X * Y) := by
  intro i j
  exact J.sum_mem fun r _ => J.mul_mem_left _ (hy r j)

lemma mul [Fintype V] {X : Matrix U V K} {Y : Matrix V W K}
    (hx : Within J X) (hy : Within M Y) :
    Within (J*M) (X * Y) :=
  fun i j => (J*M).sum_mem fun r _ => Ideal.mul_mem_mul (hx i r) (hy r j)

lemma eq_zero {X : Matrix U V K} (hx : Within J X) (hj : J = ⊥) : X = 0 := by
  subst J
  ext i j
  exact hx i j

omit [Fintype I] [LinearOrder I] in
lemma squares {X : Matrix I I K} (hx : Within J X) : Within (J*J) (sqEntries X) := by
  intro i j
  simp only [sqEntries,of_apply,sq]
  exact Ideal.mul_mem_mul (hx i j) (hx i j)

lemma exterior {X : Matrix I I K} (hx : Within J X) : Within (J*J) (L X) := by
  intro i j
  exact (J*J).add_mem (Ideal.mul_mem_mul (hx _ _) (hx _ _)) (Ideal.mul_mem_mul (hx _ _) (hx _ _))

lemma qBlock {X : Matrix I I K} (hx : Within J X) : Within (J*J) (Q X) :=
  fun _ _ => Ideal.mul_mem_mul (hx _ _) (hx _ _)

lemma pBlock {X : Matrix I I K} (hx : Within J X) : Within (J*J) (P X) :=
  fun _ _ => Ideal.mul_mem_mul (hx _ _) (hx _ _)

lemma rBlock {X : Matrix I I K} (hx : Within J X) : Within (J*J) (R X) :=
  fun _ _ => Ideal.mul_mem_mul (hx _ _) (hx _ _)

lemma mixBlock {X Y : Matrix I I K} (hx : Within J X) (hy : Within M Y) :
    Within (J*M) (mix X Y) :=
  fun _ _ => (J*M).add_mem
    (Ideal.mul_mem_mul (hx _ _) (hy _ _)) (Ideal.mul_mem_mul (hx _ _) (hy _ _))

lemma conj {X : Matrix I I K} (hx : Within J X) (G : (Matrix I I K)ˣ) :
    Within J (act G X) := (hx.left _).right _

end Within

section Vanish

omit [CharP K 2]

variable {J : Ideal K} (hj : J*J = ⊥)
include hj

lemma q_vanish {X Y : Matrix I I K} (hx : Within J X) (hy : Within J Y) :
    q X Y = 0 := by rw [q,(hx.mixBlock hy).eq_zero hj,trace_zero]

lemma d_vanish {X : Matrix I I K} (hx : Within J X) (A U : Matrix I I K) :
    d A U X = 0 := by
  simp [d,g,hx.squares.eq_zero hj,hx.exterior.eq_zero hj,hx.pBlock.eq_zero hj]

lemma d_vanish_left {A : Matrix I I K} (ha : Within J A) (X : Matrix I I K) :
    d A 0 X = 0 := by
  simp [d,g,ha.qBlock.eq_zero hj,ha.rBlock.eq_zero hj]

lemma r_vanish {X : Matrix I I K} (hx : Within J X) (G : (Matrix I I K)ˣ) (U : Matrix I I K) :
    r G U X = 0 := d_vanish hj (hx.left _) _ _

end Vanish

end WittCoordinates

end
end CommutingLifts
