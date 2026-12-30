module
public import CommutingLifts.WittMatrix

/-!
# The second coordinate of a matrix trace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

omit [CharP K 2] in
lemma exterior_one : L (1 : Matrix I I K) = 1 := by
  ext p j
  have hp : p.val.1 < p.val.2 := Sign.mem_lt.mp p.property
  have hj : j.val.1 < j.val.2 := Sign.mem_lt.mp j.property
  simp only [L,mix,of_apply,Matrix.one_apply]
  have hs : (if p.val.1 = j.val.2 then (1 : K) else 0) *
      (if p.val.2 = j.val.1 then 1 else 0) = 0 := by
    split
    · rename_i e
      rw [ite_eq_right (ne_of_gt (lt_trans hj (e ▸ hp))),mul_zero]
    · exact zero_mul _
  rw [hs,add_zero]
  by_cases h : p = j
  · subst p
    simp
  · rw [ite_eq_right h]
    split
    · rename_i he
      have hn : p.val.2 ≠ j.val.2 :=
        fun ht => h (Subtype.ext <| Prod.ext he ht)
      rw [ite_eq_right hn,mul_zero]
    · exact zero_mul _

omit [CharP K 2] in
lemma right_one : P (1 : Matrix I I K) = 0 := by
  ext i p
  have hp : p.val.1 < p.val.2 := Sign.mem_lt.mp p.property
  simp only [P,of_apply,Matrix.one_apply,Matrix.zero_apply]
  split
  · rename_i e
    rw [ite_eq_right (ne_of_lt (e.symm ▸ hp)),mul_zero]
  · exact zero_mul _

omit [Fintype I] [CharP K 2] in
lemma square_one : sqEntries (1 : Matrix I I K) = 1 := by
  ext i j
  simp [sqEntries,Matrix.one_apply]

/-- The directional correction for an actual lift. -/
def dir (A : Matrix I I (WTwo 2 K)) (X : Matrix I I K) :=
  d (first A) (snd A) X

theorem dir_mul (A B : Matrix I I (WTwo 2 K)) (X : Matrix I I K) :
    dir (A*B) X = dir A (first B * X) + dir B (X * first A) := by
  rw [dir,map_mul,snd_mul,d_mul]
  rfl

lemma dir_polar (A : Matrix I I (WTwo 2 K)) (X Y : Matrix I I K) :
    dir A (X+Y) = dir A X + dir A Y +
        (q (first A * X) (first A * Y) + q (X * first A) (Y * first A)) :=
  d_polar _ _ _ _

theorem dir_one (A : Matrix I I (WTwo 2 K)) :
    dir A 1 = e (first A) + second (trace A) := by
  rw [dir,d,g,exterior_one,right_one,square_one,mul_one,Matrix.mul_zero,add_zero,mul_one]
  simp only [e,q,Matrix.trace,diag_apply,R,mix,snd,Matrix.map_apply,of_apply,second_sum]
  rw [← Finset.sum_coe_sort (Sign.pairs I .lt),Finset.sum_add_distrib]
  have h : ∀ i j, first A i j = residue 2 K (A i j) := fun _ _ => rfl
  simp only [h, mul_comm (residue 2 K (A _ _)) (residue 2 K (A _ _))]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- Moving a Witt lift from one slot of the tensor correction to the other. -/
theorem exchange (A B : Matrix I I (WTwo 2 K)) :
    second (trace (A*B)) = dir A (first B) + dir B (first A) + e (first A * first B) := by
  have h := dir_one (A * B)
  rw [dir_mul,mul_one,one_mul,map_mul] at h
  rw [h,add_comm (e _),add_assoc,CharTwo.add_self_eq_zero,add_zero]

end WittCoordinates

end
end CommutingLifts
