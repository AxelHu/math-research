module
public import CommutingLifts.WittCoordinates
public import CommutingLifts.Direction

/-!
# The second coordinate of matrix multiplication and the deep kernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

def second (x : WTwo 2 K) : K := TruncatedWittVector.coeff 1 x

omit [CharP K 2] in
lemma second_zero : second (0 : WTwo 2 K) = 0 := TruncatedWittVector.coeff_zero _ _ _ _

omit [CharP K 2] in
lemma second_one : second (1 : WTwo 2 K) = 0 :=
  WittVector.one_coeff_eq_of_pos 2 K 1 (by decide)

lemma second_add (x y : WTwo 2 K) :
    second (x+y) = second x + second y + residue 2 K x * residue 2 K y :=
  add_coeff_snd x.out y.out

lemma second_mul (x y : WTwo 2 K) :
    second (x*y) = residue 2 K x ^ 2 * second y + second x * residue 2 K y ^ 2 :=
  mul_coeff_snd x.out y.out

lemma second_twice (x : WTwo 2 K) :
    second (x+x) = residue 2 K x ^ 2 := by
  rw [second_add,CharTwo.add_self_eq_zero,zero_add,sq]

lemma second_sum (x : I → WTwo 2 K) :
    second (∑ i, x i) = (∑ i, second (x i)) +
      ∑ p ∈ Sign.pairs I .lt, residue 2 K (x p.1) * residue 2 K (x p.2) := by
  have ht : (WittVector.truncate 2) (∑ i, (x i).out) = ∑ i, x i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => TruncatedWittVector.truncateFun_out _
  rw [← ht]
  exact sum_coeff_snd (fun i => (x i).out)

def first : Matrix I I (WTwo 2 K) →+* Matrix I I K := (residue 2 K).mapMatrix

def snd (A : Matrix I I (WTwo 2 K)) : Matrix I I K := A.map second

def reduce : (Matrix I I (WTwo 2 K))ˣ →* (Matrix I I K)ˣ :=
  Units.map first.toMonoidHom

lemma snd_mul (A B : Matrix I I (WTwo 2 K)) :
    snd (A*B) = Multiplier.prod₂ (first A) (snd A) (first B) (snd B) := by
  ext i j
  simp only [snd,first,RingHom.mapMatrix_apply,Multiplier.prod₂,Matrix.add_apply,
    Matrix.map_apply,Matrix.mul_apply,second_sum,second_mul,Finset.sum_add_distrib,
    sqEntries,carry,of_apply,map_mul,mul_assoc]

def deep (Y : Matrix I I (WTwo 2 K)) : Matrix I I (WTwo 2 K) := 1 + (Y+Y)

omit [Fintype I] in
lemma kernel_val (Y : Matrix I I (WTwo 2 K)) :
    snd (deep Y) = sqEntries (Y.map (residue 2 K)) := by
  ext i j
  simp only [snd,deep,Matrix.map_apply,Matrix.add_apply,Matrix.one_apply,second_add,
    map_add,CharTwo.add_self_eq_zero,mul_zero,add_zero,zero_add,sqEntries,of_apply,sq]
  split <;> simp [second_one,second_zero]

lemma kernel_first (Y : Matrix I I (WTwo 2 K)) : first (deep Y) = 1 := by
  rw [deep,map_add,map_add,map_one,matrix_twice,add_zero]

end WittCoordinates

end
end CommutingLifts
