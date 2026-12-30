module
public import CommutingLifts.Extension
public import CommutingLifts.Square
public import Mathlib.Tactic.Abel

/-!
# Multiplying the adjusted squares
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {R I : Type*} [CommRing R] [Fintype I] [LinearOrder I]

open Sign

lemma sum_square (g : I → R) : (∑ i, g i)^2 =
    (∑ i, g i ^ 2) + 2 * ∑ p ∈ pairs I lt, g p.1 * g p.2 := by
  let w := fun p : I × I => g p.1 * g p.2
  have he : (∑ p ∈ pairs I gt, w p) = ∑ p ∈ pairs I lt, w p := by
    rw [sum_swap]
    apply Finset.sum_congr rfl
    intro p _
    exact mul_comm _ _
  rw [sq,Finset.sum_mul_sum,← sum_three w,he,sum_eq,two_mul]
  simp only [w,sq]
  ac_rfl

lemma square_product (A B : Matrix I I R) :
    sqEntries (A * B) = sqEntries A * sqEntries B + (2 : R) • carry A B := by
  ext i j
  simp only [sqEntries,carry,of_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,
    sum_square,smul_eq_mul,mul_pow,mul_assoc]

def adjust (A X : Matrix I I R) := sqEntries A + (2 : R) • X

def remainder (A B X Y : Matrix I I R) :=
  sqEntries A * Y + X * sqEntries B - carry A B

variable {K : Type*} [Field K] [CharP K 2] {f : R →+* K}

omit [Fintype I] [LinearOrder I] in
lemma map_adjust (f : R →+* K) (A X : Matrix I I R) :
    (adjust A X).map f = sqEntries (A.map f) := by
  rw [adjust,Matrix.map_add _ (map_add f),map_sq]
  ext i j
  simp [Matrix.smul_apply,map_ofNat,CharTwo.two_eq_zero]

theorem Thickening.product_adjust (hf : Thickening f) (A B X Y : Matrix I I R) :
    adjust A X * adjust B Y =
    sqEntries (A * B) + (2 : R) • remainder A B X Y := by
  simp only [adjust,remainder,add_mul,mul_add,square_product,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hf.four,zero_smul,smul_add,smul_sub,add_zero]
  abel

lemma map_remainder (f : R →+* K) (A B X Y : Matrix I I R) :
    (remainder A B X Y).map f =
    sqEntries (A.map f) * Y.map f + X.map f * sqEntries (B.map f) +
      carry (A.map f) (B.map f) := by
  rw [remainder,Matrix.map_sub _ (map_sub f),Matrix.map_add _ (map_add f),
    Matrix.map_mul,Matrix.map_mul,map_sq,map_sq,map_carry]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,CharTwo.sub_eq_add]

theorem Thickening.adjust_commute (hf : Thickening f) {A B X Y : Matrix I I R}
    (hab : Commute (A.map f) (B.map f))
    (hxy : delta (sqEntries (A.map f)) (sqEntries (B.map f)) (X.map f) (Y.map f) =
       defect (A.map f) (B.map f)) :
    Commute (adjust A X) (adjust B Y) := by
  change adjust A X * adjust B Y = adjust B Y * adjust A X
  rw [hf.product_adjust,hf.product_adjust]
  congr 1
  · apply hf.eq_square
    rw [Matrix.map_mul,Matrix.map_mul,hab.eq]
  · apply hf.eq_double
    rw [map_remainder,map_remainder]
    apply add_right_cancel (b := sqEntries (B.map f) * X.map f + Y.map f * sqEntries (A.map f)
      + carry (B.map f) (A.map f))
    rw [matrix_twice]
    refine Eq.trans ?_ (sum_of_eq hxy)
    unfold delta defect
    ac_rfl

end
end CommutingLifts
