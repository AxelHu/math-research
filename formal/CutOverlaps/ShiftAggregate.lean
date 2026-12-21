import CutOverlaps.ShiftSpread

/-! One bill for the unordered pairs. No diagonal
contribution is included in the root total. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Narrow

variable {Ω : Type*} {m : ℕ}

def pairs (B : Fin m → Bill Ω) : Bill Ω :=
  Bill.family univ fun i => Bill.family univ fun j =>
    if i < j then (B i).root (B j) else Bill.empty Ω

def half (B : Fin m → Bill Ω) (C : Set Ω) (i j : Fin m) :=
  if i < j then Real.sqrt (B i C * B j C) else 0

theorem half_nn (B : Fin m → Bill Ω) (C : Set Ω) (i j : Fin m) :
    0 ≤ half B C i j := by
  unfold half
  split <;> [exact Real.sqrt_nonneg _;exact le_rfl]

theorem pairs_at (B : Fin m → Bill Ω) (C : Set Ω) :
    pairs B C = ∑ i, ∑ j, half B C i j := by
  simp only [pairs,Bill.family]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold half
  split <;> rfl

theorem row (B : Fin m → Bill Ω) (C : Set Ω) (i : Fin m) :
    ∑ j ∈ univ.erase i, Real.sqrt (B i C * B j C) ≤ pairs B C := by
  rw [pairs_at,←sum_erase_add _ (fun k => ∑ j, half B C k j) (mem_univ i)]
  have h : (∑ j, half B C i j) = ∑ j ∈ univ.erase i, half B C i j := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp [half]
  rw [h,←sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have ne := (mem_erase.mp hj).1
  have charge : half B C j i ≤ ∑ k, half B C j k :=
    single_le_sum (fun k _ => half_nn B C j k) (mem_univ i)
  refine le_trans ?_ (add_le_add charge le_rfl)
  rcases lt_or_gt_of_ne ne with h|h
  · simp only [half,if_pos h,if_neg (not_lt.mpr h.le),add_zero,mul_comm (B j C),le_refl]
  simp only [half,if_pos h,if_neg (not_lt.mpr h.le),zero_add,le_refl]

end CutOverlaps.Dictionary.Narrow
