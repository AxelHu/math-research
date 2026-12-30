module
public import CommutingLifts.EndpointFusionStrings

/-!
# Computing both dimensions of the graded centralizer by columns
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Strings

variable {ι : Type*}

/-- Zero-based column count at height h+1. -/
def count (I : Finset ι) (length : ι → ℕ) (h : ℕ) : ℤ :=
  ∑ i ∈ I, if h < length i then (1 : ℤ) else 0

lemma cutoff (a b n : ℕ) (ha : a ≤ n) :
    ∑ h ∈ range n,
      (if h < a then (1 : ℤ) else 0) * (if h < b then (1 : ℤ) else 0)
      = (min a b : ℕ) := by
  classical
  have h₁ : (range n).filter (fun h ↦ h < min a b) = range (min a b) := by
    ext h
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ h ∈ range n, if h < min a b then (1 : ℤ) else 0 := by
        apply sum_congr rfl
        intro h _
        split_ifs <;> simp_all <;> omega
    _ = _ := by rw [← sum_filter, h₁]; simp

theorem squares (I : Finset ι) (length : ι → ℕ) (n : ℕ)
    (hn : ∀ i ∈ I, length i ≤ n) :
    (∑ h ∈ range n, (count I length h)^2) =
       ∑ i ∈ I, ∑ j ∈ I, ((min (length i) (length j) : ℕ) : ℤ) := by
  unfold count
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => cutoff _ (length j) _ (hn i hi)

/-- Number of even maps in a single ordered pair of strings. -/
def evenMaps (a b : ℕ) (s t : ℤ) : ℤ :=
  ∑ h ∈ range (min a b), if s*t*alt (b-a+h) = 1 then (1 : ℤ) else 0

theorem evenTwice (a b : ℕ) (s t : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    2 * evenMaps a b s t =
       (min a b : ℕ) + s*t*trace a b := by
  have he : ((min a b : ℕ) : ℤ) = ∑ _ ∈ range (min a b), (1 : ℤ) := by simp
  unfold evenMaps trace
  rw [mul_sum, he, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold alt
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    split_ifs <;> norm_num at *

theorem evenDimension (I : Finset ι) (length : ι → ℕ) (sign : ι → ℤ)
    (n : ℕ) (hn : ∀ i ∈ I, length i ≤ n)
    (hs : ∀ i ∈ I, sign i = 1 ∨ sign i = -1)
    (h : ∑ i ∈ I, sign i * parity (length i) = 2) :
    2 * ∑ i ∈ I, ∑ j ∈ I, evenMaps (length i) (length j) (sign i) (sign j) =
       (∑ j ∈ range n, count I length j ^ 2) + 4 := by
  have h₀ := centralizer I length sign
  rw [h] at h₀
  norm_num at h₀
  rw [squares I length n hn, ← h₀]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    evenTwice (length i) (length j) _ _ (hs i hi) (hs j hj)

end Strings

end EndpointFusion

end
end CommutingLifts
