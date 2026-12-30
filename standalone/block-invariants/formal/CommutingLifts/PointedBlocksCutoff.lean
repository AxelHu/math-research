module
public import CommutingLifts.PointedBlocksBrief

/-!
# A rank certificate from four widths and the shorter identification window
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Newton

/-- Only four values of the original sequence are needed: two first differences. -/
theorem sparse (m : ℕ) (b delta : ℕ → ℕ)
    (hd : ∀ j, delta j + b (j+1) = delta (j+1)) :
    bound m b = 1 + (delta m - delta (m/2)) := by
  have he : ∑ i ∈ range m, (if Even i then b (m - i/2) else 0) =
      ∑ j ∈ range (m - m/2), b (m/2 + j + 1) := by
    rw [← sum_filter]
    refine sum_nbij' (fun i => m - i/2 - m/2 - 1)
      (fun j => 2 * (m - (m/2 + j+1))) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_range, Nat.even_iff]
      omega
    · simp only [mem_filter, mem_range, Nat.even_iff]
      omega
    · simp only [mem_filter, mem_range, Nat.even_iff]
      omega
    · simp only [mem_range]
      omega
    · intro i hi
      simp only [mem_filter, mem_range, Nat.even_iff] at hi
      congr 1
      omega
  have ht (n : ℕ) : delta (m/2) + ∑ j ∈ range n, b (m/2+j+1) = delta (m/2+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← Nat.add_assoc, ih, hd, ← Nat.add_assoc]
  have hv := ht (m - m/2)
  rw [show m/2 + (m - m/2) = m by omega] at hv
  rw [bound, he]
  omega

end Newton

namespace Recovery

open Series

variable {K : Type*} [Field K] [CharZero K] {m R : ℕ}

theorem cutoff (hm : 0 < m)
    (α β : Multiset ℕ) (hα : 0 ∉ α) (hβ : 0 ∉ β)
    (rα : α.card ≤ R) (rβ : β.card ≤ R)
    (s u : ℕ → PowerSeries K) (a b : ℕ → K)
    (hs : ∀ j > 0, Represents m (height α j) (s j) (a j))
    (hu : ∀ j > 0, Represents m (height β j) (u j) (b j))
    (vs : ∀ j > 0, Brief m R (s j)) (vu : ∀ j > 0, Brief m R (u j))
    (h : ∀ j > 0, agrees (s j) (u j) ((R - 1) * m + 1)) :
    α = β ∧ (∀ j > 0, a j = b j) ∧ (∀ j > 0, s j = u j) := by
  have he (j : ℕ) (hj : 0 < j) : s j = u j :=
    brief_identify hm (vs j hj) (vu j hj) (h j hj)
  have hr := recover hm α β hα hβ rα rβ s u a b hs hu
    (fun j hj i _ => by rw [he j hj])
  exact ⟨hr.1, hr.2, he⟩

end Recovery

end PointedBlocks

end
end CommutingLifts
