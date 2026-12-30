module
public import CommutingLifts.EndpointFusionDivided

/-!
# Reversing the triangular matrix of marked contributions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Series

variable {K : Type*} [Field K]

def forward (z w : ℕ → K) (i j : ℕ) : K :=
  (∏ k ∈ Ico i j, w k) / ∏ k ∈ Ico (i+1) (j+1), (z i - z k)

def restore (z w : ℕ → K) (i : ℕ) : K :=
  (∏ k ∈ range i, w k) / ∏ k ∈ range i, (z i - z k)

/-- Join the two parts of a divided difference at the omitted index. -/
theorem join (z w : ℕ → K) {i j : ℕ} (h : i ≤ j) :
    restore z w i * forward z w i j =
      (∏ k ∈ range j, w k) * weight z (range (j+1)) i := by
  have he : (range (j+1)).erase i = range i ∪ Ico (i+1) (j+1) := by
    ext x
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range i) (Ico (i+1) (j+1)) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_range, mem_Ico] at hx hx'
    omega
  rw [restore, forward, div_mul_div_comm, prod_range_mul_prod_Ico w h, weight,
    he, prod_union hd, div_eq_mul_inv]

theorem column (z w : ℕ → K) (j : ℕ) (hz : Set.InjOn z ↑(range (j+1))) :
    ∑ i ∈ range (j+1), restore z w i * forward z w i j =
      if j = 0 then 1 else 0 := by
  calc
    _ = (∏ k ∈ range j, w k) * ∑ i ∈ range (j+1), weight z (range (j+1)) i := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => join z w (by simpa using hi)
    _ = _ := by
        rw [constant _ _ hz (by simp), card_range]
        by_cases h : j = 0 <;> simp [h]

/-- Eliminate all higher terms. Each data point sees only its own tail. -/
theorem recover (z w X Y : ℕ → K) {h : ℕ} (hz : Set.InjOn z ↑(range (h+1)))
    (hy : ∀ i ≤ h, Y i = ∑ j ∈ Ico i (h+1), forward z w i j * X j) :
    ∑ i ∈ range (h+1), restore z w i * Y i = X 0 := by
  calc
    _ = ∑ i ∈ range (h+1), ∑ j ∈ range (h+1),
         if i ≤ j then restore z w i * forward z w i j * X j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [hy i (by simpa using hi), mul_sum, ← sum_filter]
      have hf : (range (h+1)).filter (i ≤ ·) = Ico i (h+1) := by
        ext
        simp [and_comm]
      rw [hf]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = ∑ j ∈ range (h+1), (if j = 0 then 1 else 0) * X j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hle : j+1 ≤ h+1 := mem_range.mp hj
      have hf : (range (h+1)).filter (· ≤ j) = range (j+1) := by
        ext l
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, hf, ← sum_mul, column z w j (hz.mono (range_mono hle))]
    _ = _ := by simp

end Series

end EndpointFusion

end
end CommutingLifts
