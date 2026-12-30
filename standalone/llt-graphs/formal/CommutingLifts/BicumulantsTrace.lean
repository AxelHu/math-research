module
public import CommutingLifts.BicumulantsDualBasis

/-!
# A matrix formula for the entire bigraded character
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix

namespace Packed

variable {B G K I : Type*} [Fintype B] [Fintype G] [Field K] (D : Packed B G)

theorem finrank_unprojected (K : Type*) [Field K] (d : Bi) :
    finrank K (D.space d K) = D.mult (Convolution.id B K) d := by
  rw [← D.filtered_rank]
  have he : Fourier.op (D.action d K) (Convolution.id B K) = LinearMap.id := by
    simp [Fourier.op,Convolution.id,ite_smul]
    rfl
  rw [he,LinearMap.range_id,finrank_top]

variable [Fintype I] [DecidableEq I] (u v : I → Word B G) (P : Matrix I I K)
  (hi : P * (.of fun i j => (D.blank.top (u i) (v j) : K)) = 1)
  (hc : Fintype.card I = Fintype.card (Perm B))

include hi hc in
theorem finrank_at [CharZero K] (d : Bi) :
    finrank K (D.space d K) = Fintype.card {j : I // (v j).wt = d} := by
  rw [D.finrank_unprojected]
  apply D.mult_eq _ u v
  · have he : D.gram (Convolution.id B K) u v =
        .of fun i j => (D.blank.top (u i) (v j) : K) := by
      ext i j
      exact D.unit _ _
    rw [he]
    exact same_det (Matrix.det_ne_zero_of_left_inverse hi)
  · rw [Convolution.id_apply,Matrix.rank_one,hc]

def diagonalEntry (g : Perm B) (j : I) : K :=
  ∑ i, P j i * (D.blank.top (u i) ((v j).act g⁻¹) : K)

include hi hc in
theorem trace_at [CharZero K] (g : Perm B) (d : Bi) :
    LinearMap.trace K _ (D.action d K g) =
      ∑ j : {j : I // (v j).wt = d}, D.diagonalEntry u v P g j.val := by
  let J := {j : I // (v j).wt = d}
  let w (j : J) : Word.Piece B G d := ⟨v j.val,j.property⟩
  let b (j : J) := D.generator d (K := K) (w j)
  let p (j : J) := D.functional d u P j.val
  have hp (i j : J) : p i (b j) = if i = j then 1 else 0 := by
    have h := congrArg (fun A : Matrix I I K => A i.val j.val) hi
    rw [Matrix.mul_apply,Matrix.one_apply] at h
    unfold p b
    rw [D.test]
    by_cases he : i = j <;> simpa [he,Subtype.val_inj,w] using h
  rw [Frobenius.trace_by_duals b p (fun i j => by
    by_cases h : i = j <;> simp [hp,h]) (D.finrank_at u v P hi hc d).symm]
  apply sum_congr rfl
  intro j _
  unfold b p
  rw [D.move,D.test]
  rfl

include hi hc in
theorem trace_formula [CharZero K] (g : Perm B) :
    D.gradedTrace K g =
      ∑ j, AddMonoidAlgebra.single (v j).wt (D.diagonalEntry u v P g j) := by
  apply AddMonoidAlgebra.ext
  ext d
  rw [D.gradedTrace_at,D.trace_at u v P hi hc]
  simp only [AddMonoidAlgebra.coeff_sum,_root_.sum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  rw [← sum_filter,sum_subtype _ (show ∀ j : I, j ∈ univ.filter (fun j => d = (v j).wt)
    ↔ (v j).wt = d from fun _ => by simp [eq_comm])]
  by_cases h : d ≤ D.bidegree
  · rw [ite_eq_left h]
  · have he : Fintype.card {j : I // (v j).wt = d} = 0 := by
      rw [← D.finrank_at u v P hi hc,D.finrank_unprojected]
      exact not_ne_iff.mp (mt (D.support_le _ d) h)
    have ht := Fintype.card_eq_zero_iff.mp he
    rw [ite_eq_right h,sum_of_isEmpty]

end Packed

end Bicumulants

end
end CommutingLifts
