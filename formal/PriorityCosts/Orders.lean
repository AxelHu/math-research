import PriorityCosts.Projection
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

/-!
A permutation numbered from its last label. The earliest meeting of a
set is the maximum reverse rank. Thus the statistic tested by the
inversion theorem is the actual first-hit score.
-/
noncomputable section
namespace PriorityCosts
open Finset

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

def tail (σ : Fin n ≃ ι) (r : ℕ) : Finset ι :=
  (univ.filter fun i : Fin n => i.val < r).image σ

def first (σ : Fin n ≃ ι) (S : Finset ι) := S.sup (fun x => (σ.symm x).val)

def drop (B : ℕ → ℝ) (r : ℕ) := B r - B (r-1)

theorem tail_card (σ : Fin n ≃ ι) {r : ℕ} (hr : r ≤ n) :
    (tail σ r).card = r := by
  rw [tail, card_image_of_injective _ σ.injective]
  calc
    _ = (range r).card := by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      · exact fun _ _ _ _ h => Fin.ext h
      · intro j hj
        have hjr := mem_range.mp hj
        exact ⟨⟨j,hjr.trans_le hr⟩, mem_filter.mpr ⟨mem_univ _,hjr⟩,rfl⟩
    _ = r := card_range r

theorem tail_subset (σ : Fin n ≃ ι) (S : Finset ι) {r : ℕ} (hr : 0 < r) :
    S ⊆ tail σ r ↔ first σ S < r := by
  unfold first
  rw [Finset.sup_lt_iff (show (⊥:ℕ) < r from hr)]
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (h hx)
    rw [σ.symm_apply_apply]
    exact (mem_filter.mp hi).2
  · intro h x hx
    exact mem_image.mpr ⟨σ.symm x,mem_filter.mpr ⟨mem_univ _,h x hx⟩,σ.apply_symm_apply x⟩

omit [DecidableEq ι] in
theorem first_le (σ : Fin (n+1) ≃ ι) (S : Finset ι) : first σ S ≤ n := by
  exact Finset.sup_le fun x _ => Nat.le_of_lt_succ (σ.symm x).isLt

theorem telescope (B : ℕ → ℝ) (j k : ℕ) :
    ∑ r ∈ range (k+1), drop B r * (if j < r then 1 else 0) =
      B k - B (min j k) := by
  induction k with
  | zero => simp [drop]
  | succ k ih =>
    rw [sum_range_succ,ih]
    by_cases hj : j < k+1
    · rw [if_pos hj,min_eq_left (Nat.le_of_lt_succ hj),min_eq_left hj.le,
        drop,Nat.add_sub_cancel,mul_one]
      ring
    · have h := le_of_not_gt hj
      rw [if_neg hj,min_eq_right (Nat.le_of_succ_le h),min_eq_right h,mul_zero]
      ring

theorem score_first (B : ℕ → ℝ) (σ : Fin (n+1) ≃ ι) (S : Finset ι) :
    score (n+1) (B n) (drop B) (tail σ) S = B (first σ S) := by
  unfold score
  have ht := telescope B (first σ S) n
  rw [min_eq_left (first_le σ S)] at ht
  have eq : ∑ r ∈ range (n+1), drop B r * (if S ⊆ tail σ r then 1 else 0) =
      B n - B (first σ S) := by
    refine Eq.trans ?_ ht
    apply sum_congr rfl
    intro r _
    by_cases hr : 0 < r
    · simp only [tail_subset σ S hr]
    · have hr' : r = 0 := by omega
      simp [hr',drop]
  rw [eq]
  ring

end PriorityCosts
