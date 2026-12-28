module
public import CommutingLifts.CollisionsRowDistribution

/-!
# Counting the two diagonals by integer interval intersections
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset Polynomial
open scoped Classical

namespace Rows

variable {a b j u v m n : ℕ} {x y : ℤ}


def aligned (x y : ℤ) (f : Fin a → Fin 2) (g : Fin b → Fin 2) :=
  #{p : Fin a × Fin b | x+p.1.val = y+p.2.val ∧ g p.2 < f p.1}

theorem aligned_sum (x y : ℤ) (f : Fin a → Fin 2) (g : Fin b → Fin 2) :
    aligned x y f g =
      ∑ i, ∑ k, if x+i.val = y+k.val ∧ g k < f i then 1 else 0 := by
  rw [aligned,card_filter,Fintype.sum_prod_type]

theorem common_count (x y : ℤ) (hu : u ≤ a) (hv : v ≤ b) :
    aligned x y (binary a u) (binary b v) = common x y a b u v := by
  let lo := max (x+a-u) y
  let hi := min (x+a) (y+b-v)
  let s := univ.filter fun p : Fin a × Fin b =>
    x+p.1.val = y+p.2.val ∧ binary b v p.2 < binary a u p.1
  have h (p : Fin a × Fin b) : p ∈ s ↔ x+p.1.val = y+p.2.val ∧
      lo ≤ x+p.1.val ∧ x+p.1.val < hi := by
    unfold s
    rw [mem_filter,and_iff_right (mem_univ _)]
    simp only [lo,hi,binary]
    split_ifs <;> omega
  change s.card = (hi-lo).toNat
  rw [← card_range (hi-lo).toNat]
  apply card_bij (fun p _ => (x+p.1.val-lo).toNat)
  · intro p hp
    have he := (h p).mp hp
    rw [mem_range]
    omega
  · intro p hp q hq he
    have hp' := (h p).mp hp
    have hq' := (h q).mp hq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  intro t ht
  rw [mem_range] at ht
  have hlo : y ≤ lo := le_max_right _ _
  have hhi : hi ≤ x+a := min_le_left _ _
  have hhi' : hi ≤ y+b-v := min_le_right _ _
  have hlo' : x+a-u ≤ lo := le_max_left _ _
  let i : Fin a := ⟨(lo+t-x).toNat,by omega⟩
  let k : Fin b := ⟨(lo+t-y).toNat,by omega⟩
  refine ⟨(i,k),(h _).mpr ?_,?_⟩ <;> dsimp [i,k] <;> omega

theorem overlap_count (h : x ≤ y) :
    aligned x y (binary a a) (binary b 0) = overlap x y a b := by
  rw [common_count _ _ le_rfl (Nat.zero_le _)]
  unfold common overlap
  omega

end Rows

end Collisions

end
end CommutingLifts
