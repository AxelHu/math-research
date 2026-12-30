module
public import CommutingLifts.Square

/-!
# The blocks of the tensor square
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Tensor

/-- Strictly ordered pairs indexing the two copies of the exterior square. -/
abbrev W (I : Type*) [Fintype I] [LinearOrder I] := ↥(Sign.pairs I .lt)

lemma split_sum (f : I → I → K) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + ∑ a : W I, (f a.val.1 a.val.2 + f a.val.2 a.val.1) := by
  let w := fun p : I × I => f p.1 p.2
  rw [← Sign.sum_three w,Sign.sum_eq,Sign.sum_swap Sign.gt]
  change (∑ p ∈ Sign.pairs I .lt, w p) + (∑ i, w (i,i)) +
    (∑ p ∈ Sign.pairs I .lt, w p.swap) =
    (∑ i, w (i,i)) + ∑ a : W I, (w a.val + w a.val.swap)
  rw [Finset.sum_add_distrib,Finset.sum_coe_sort,
    Finset.sum_coe_sort (Sign.pairs I .lt) (fun p => w p.swap)]
  ac_rfl

/-- The off-diagonal block from the diagonal to the exterior square. -/
def Q (A : Matrix I I K) : Matrix (W I) I K :=
  Matrix.of fun r j => A r.val.1 j * A r.val.2 j

/-- The off-diagonal block from the quotient to the diagonal. -/
def P (A : Matrix I I K) : Matrix I (W I) K :=
  Matrix.of fun r j => A r j.val.1 * A r j.val.2

/-- The extreme upper-right block. -/
def R (A : Matrix I I K) : Matrix (W I) (W I) K :=
  Matrix.of fun r j => A r.val.2 j.val.1 * A r.val.1 j.val.2

/-- The row-indexed cross terms of two matrices. -/
def mix (A B : Matrix I I K) : Matrix (W I) (W I) K :=
  Matrix.of fun r j =>
    A r.val.1 j.val.1 * B r.val.2 j.val.2 + A r.val.1 j.val.2 * B r.val.2 j.val.1

/-- The exterior square in characteristic two. -/
def L (A : Matrix I I K) := mix A A

def crossP (A B : Matrix I I K) : Matrix I (W I) K :=
  Matrix.of fun i j => A i j.val.1 * B i j.val.2 + A i j.val.2 * B i j.val.1

theorem carry_factor (A B : Matrix I I K) : carry A B = P A * Q B := by
  ext i j
  simp only [carry,P,Q,of_apply,Matrix.mul_apply]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro p _
  ac_rfl

end Tensor

end
end CommutingLifts
