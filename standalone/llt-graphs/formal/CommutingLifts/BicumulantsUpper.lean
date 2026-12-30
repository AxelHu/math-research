module
public import CommutingLifts.BicumulantsGram

/-!
# Projector rank on the apolar family is bounded by regular rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Packed
open Convolution
variable {B G K I J : Type*} [Fintype B] [Field K]
  (D : Packed B G) (c : Perm B → K)

def evaluated (u : I → Word B G) (v : J → Word B G) : Matrix I J K :=
  Filtered.rows (D.grid K) u * (op c * Filtered.cols (D.grid K) v)

theorem expansion (u : I → Word B G) (v : J → Word B G) (i : I) (j : J) :
    D.evaluated c u v i j =
      ∑ g, c g * (D.grid K).pair (D.grid K) (u i) ((v j).act g) := by
  let L := D.grid K
  have hs (σ : Perm B) : (op c * Filtered.cols L v) σ j =
      ∑ g, c g * L.entry ((v j).act g) σ := by
    rw [Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun g => ?_)
    change _ = c (g * σ * σ⁻¹) * L.entry (v j) (g * σ)
    rw [mul_inv_cancel_right]
    rfl
  change (Filtered.rows L u * (op c * Filtered.cols L v)) i j =
    ∑ g, c g * L.pair L (u i) ((v j).act g)
  rw [Matrix.mul_apply]
  simp only [hs,Board.pair,Filtered.rows,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro σ _
  ring

theorem matching (u : I → Word B G) (v : J → Word B G) (i : I) (j : J)
    (h : total (u i).wt + total (v j).wt ≤ D.blank.vol) :
    D.evaluated c u v i j = (D.grid K).denom * D.gram c u v i j := by
  rw [D.expansion,gram,of_apply,entry,Finset.mul_sum]
  apply sum_congr rfl
  intro g _
  rw [(D.grid K).top_pair _ _ (by rw [Word.wt_act]; exact h),mul_left_comm]
  rfl

variable [CharZero K]

theorem full_lifts [Fintype I] (u v : I → Word B G) (h : (D.gram c u v).det ≠ 0) :
    (D.evaluated c u v).det ≠ 0 := by
  have hh : ((D.grid K).denom • D.gram c u v).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ D.nonzero_grid) h
  rw [Square.initial _ _ (fun i => total (u i).wt) (fun j => total (v j).wt)
    D.blank.vol hh]
  · exact hh
  · intro i j hn
    rw [Matrix.smul_apply,smul_eq_mul,gram,Matrix.of_apply,D.zero c hn,mul_zero]
  · exact fun i j hi => D.matching c u v i j hi

omit [CharZero K] in
theorem eval_le [Fintype J] (u : I → Word B G) (v : J → Word B G) :
    (D.evaluated c u v).rank ≤ (op c).rank := by
  let L := Filtered.rows (D.grid K) u
  let R := Filtered.cols (D.grid K) v
  exact (Matrix.rank_mul_le_right L (op c * R)).trans (Matrix.rank_mul_le_left (op c) R)

theorem full_bound [Fintype I] (u v : I → Word B G) (h : (D.gram c u v).det ≠ 0) :
    Fintype.card I ≤ (op c).rank := by
  have hh : (D.evaluated c u v).rank = Fintype.card I :=
    Matrix.rank_of_det_ne_zero (D.full_lifts c u v h)
  exact hh.ge.trans (D.eval_le c u v)

theorem test_bound [Fintype I] [Fintype J] (u : I → Word B G) (v : J → Word B G) (n : ℕ)
    (hn : n ≤ (D.gram c u v).rank) : n ≤ (op c).rank := by
  obtain ⟨r,l,h⟩ := Square.witness (D.gram c u v) (N := Fin n) (by rwa [Fintype.card_fin])
  have he : (D.gram c u v).submatrix r l = D.gram c (u ∘ r) (v ∘ l) := rfl
  rw [he] at h
  have hx := D.full_bound c (u ∘ r) (v ∘ l) (same_det h)
  rwa [Fintype.card_fin] at hx

/-- Upper bound by the rank of the same operator on the regular representation,
for any finite selection of coefficient tests on the apolar quotient. -/
theorem gram_le [Fintype I] [Fintype J] (u : I → Word B G) (v : J → Word B G) :
    (D.gram c u v).rank ≤ (op c).rank := by
  exact D.test_bound c u v _ le_rfl

end Packed

end Bicumulants

end
end CommutingLifts
