module
public import CommutingLifts.CollisionsRectUnit

/-!
# Binary row fillings and a permutation of all allocations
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


/-- Length of the intersection of the final u cells of the first row
and the initial b-v cells of the second. Contents are integers. -/
def common (x y : ℤ) (a b u v : ℕ) :=
  (min (x+a) (y+b-v) - max (x+a-u) y).toNat

def score (x y : ℤ) (a b u v : ℕ) :=
  common x y a b u v + common y (x-1) b a v u

def overlap (x y : ℤ) (a b : ℕ) := min (x+a-y).toNat b

/-- Tom's weight. The two rows are in diagram order, even when the
first row starts strictly to the right of the second. -/
def contact (x y : ℤ) (a b : ℕ) :=
  if x ≤ y then overlap x y a b else overlap y (x-1) b a

theorem overlap_le (h : x ≤ y) : overlap x y a b ≤ min a b := by
  unfold overlap
  omega

theorem contact_le (x y : ℤ) (a b : ℕ) : contact x y a b ≤ min a b := by
  unfold contact
  split
  · exact overlap_le (by assumption)
  rw [min_comm]
  exact overlap_le (by omega)

theorem common_shift (x y : ℤ) (a b u v : ℕ) :
    common (x-1) (y-1) a b u v = common x y a b u v := by
  unfold common
  omega

theorem swap_score (x y : ℤ) (a b u v : ℕ) :
    score x y a b u v = score y (x-1) b a v u := by
  rw [score,score,common_shift,add_comm]

/-- Fold each allocation of j large letters across the midpoint
determined by the two right endpoints. -/
def foldAt (k : ℤ) (j u : ℕ) : ℕ :=
  if 2*(u:ℤ) < k then min (j-u) (k-2*u-1).toNat else min u (2*(u:ℤ)-k).toNat

theorem fold_le (k : ℤ) (h : u ≤ j) : foldAt k j u ≤ j := by
  unfold foldAt
  split <;> omega

theorem fold_injective (k : ℤ) (hu : u ≤ j) (hv : v ≤ j)
    (he : foldAt k j u = foldAt k j v) : u = v := by
  unfold foldAt at he
  split_ifs at he <;> omega

def permutation (k : ℤ) (j : ℕ) : Perm (Fin (j+1)) :=
  Equiv.ofBijective (fun u => ⟨foldAt k j u.val,Nat.lt_succ_of_le (fold_le k (by omega))⟩)
    (Finite.injective_iff_bijective.mp fun _ _ he =>
      Fin.ext (fold_injective k (by omega) (by omega) (congrArg Fin.val he)))

theorem score_fold (h : x ≤ y) (hj : j ≤ min a b) (hu : u ≤ j) :
    score x y a b u (j-u) =
      min (overlap x y a b) (foldAt (x+a-y-b+j) j u) := by
  have hjb : j ≤ b := hj.trans (min_le_right _ _)
  rw [score,foldAt]
  split
  · rename_i hk
    have hz : common x y a b u (j-u) = 0 := by unfold common; omega
    have hf : common y (x-1) b a (j-u) u =
        min (j-u) (x+a-y-b+j-2*u-1).toNat := by
      rw [common,max_eq_left (show x-1 ≤ y+b-↑(j-u) by omega)]
      omega
    rw [hz,zero_add,hf]
    unfold overlap
    symm
    apply min_eq_right
    exact le_min ((min_le_right _ _).trans (by omega)) ((min_le_left _ _).trans (by omega))
  · rename_i hk
    have hz : common y (x-1) b a (j-u) u = 0 := by unfold common; omega
    rw [hz,add_zero,overlap,min_assoc]
    rw [min_eq_right (show min u (2*(u:ℤ) - (x+a-y-b+j)).toNat ≤ b from
      (min_le_left _ _).trans (by omega))]
    unfold common
    omega

end Rows

end Collisions

end
end CommutingLifts
