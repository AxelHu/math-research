module
public import CommutingLifts.BicumulantsUpper

/-!
# Saturation for every idempotent via its complementary idempotent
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

variable [CharZero K]

theorem projected (hc : op c * op c = op c) (u v : Perm B → Word B G)
    (h : Matrix.det (.of fun i j => (D.blank.top (u i) (v j) : K)) ≠ 0) :
    (D.gram c u v).rank = (op c).rank := by
  let a := Convolution.id B K
  have he : (D.gram a u v).rank = Fintype.card (Perm B) := by
    apply Matrix.rank_of_det_ne_zero
    have ht : D.gram a u v = .of fun i j => (D.blank.top (u i) (v j) : K) :=
      Matrix.ext fun i j => D.unit _ _
    rw [ht]
    exact h
  have h1 := Square.subadditive (D.gram c u v) (D.gram (a-c) u v)
  rw [D.subtract,add_sub_cancel,he] at h1
  have h2 := D.gram_le (a-c) u v
  rw [Convolution.sub,show op a = 1 from Convolution.id_apply] at h2
  rw [D.subtract] at h2
  have h3 : (op c).rank + (1 - op c).rank ≤ Fintype.card (Perm B) :=
    Matrix.rank_add_rank_le_card_of_mul_eq_zero (by rw [mul_sub,mul_one,hc,sub_self])
  exact le_antisymm (D.gram_le c u v) (by omega)

theorem has_minor (hc : op c * op c = op c) (h : D.complete K) :
    Nonempty (D.Minor (filtered c)) := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨r,t,hf⟩ := Square.witness (D.gram c u v) (N := Fin (op c).rank)
    (by rw [Fintype.card_fin,D.projected c hc u v h])
  exact ⟨⟨u ∘ r,v ∘ t,same_det hf⟩⟩

end Packed

end Bicumulants

end
end CommutingLifts
