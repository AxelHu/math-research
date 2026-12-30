module
public import RankTransport.Tilt

/-!
# Linear observations of a decreasing law on the cube
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K]

def readWord (x : I → Bool) (r : I → K) := ∑ i, if x i then r i else 0

def rowLoss (P : (I → Bool) → ℝ) (r : I → K) (z : K) :=
  ∑ x, if readWord x r = z then 0 else P x

omit [DecidableEq I] in
lemma reads_toggle_aux (x : I → Bool) (r : I → K) (i : I) (a : I → Bool)
    (ha : ∀ j, j ≠ i → a j = x j) (hi : a i ≠ x i) (hr : r i ≠ 0) :
    readWord a r ≠ readWord x r := by
  classical
  have he : (∑ j ∈ univ.erase i, if a j then r j else 0) =
      ∑ j ∈ univ.erase i, if x j then r j else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [ha _ (mem_erase.mp hj).1]
  unfold readWord
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => if x j then r j else 0) (mem_univ i), he]
  cases hx : x i <;> cases hy : a i <;> simp_all

lemma reads_toggle (x : I → Bool) (r : I → K) (i : I) (hr : r i ≠ 0) :
    readWord (toggle i x) r ≠ readWord x r :=
  reads_toggle_aux x r i (toggle i x) (fun j hj => toggle_other i j x hj)
    (by simp [toggle_same]) hr

/-- For each edge parallel to coordinate i at least one endpoint fails.
The smaller contribution is the endpoint on the true side of the cube. -/
lemma edge_bound (P : (I → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (hd : descending P)
    (r : I → K) (z : K) (i : I) (hr : r i ≠ 0) (x : I → Bool) :
    P x * bit (x i) + P (toggle i x) * bit (toggle i x i) ≤
      (if readWord x r = z then 0 else P x) +
      (if readWord (toggle i x) r = z then 0 else P (toggle i x)) := by
  have hx := reads_toggle x r i hr
  have ht (h : x i = false) : P (toggle i x) ≤ P x := by
    simpa only [toggle_twice i x] using hd i (toggle i x) (by simp [toggle_same,h])
  by_cases hz : readWord x r = z
  · have hu : readWord (toggle i x) r ≠ z := hx.trans_eq hz
    cases h : x i
    · simp [hz,hu,toggle_same,h,bit]
    simpa [hz,hu,toggle_same,h,bit] using hd i x h
  by_cases hu : readWord (toggle i x) r = z
  · cases h : x i
    · simpa [hz,hu,toggle_same,h,bit] using ht h
    simp [hz,hu,toggle_same,h,bit]
  cases h : x i <;> simp [hz,hu,toggle_same,h,bit,hn]

lemma row_lower (P : (I → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (hd : descending P)
    (r : I → K) (z : K) (i : I) (hr : r i ≠ 0) :
    meanBit P id i ≤ rowLoss P r z := by
  have h := sum_le_sum (s := univ) fun x _ => edge_bound P hn hd r z i hr x
  rw [sum_add_distrib,sum_add_distrib,
    toggle_sum i (fun x => P x * bit (x i)),
    toggle_sum i (fun x => if readWord x r = z then 0 else P x)] at h
  unfold rowLoss meanBit
  simp only [id_eq]
  linarith

lemma axis_reads (i : I) (x : I → Bool) :
    readWord x (Pi.single i (1 : K)) = if x i then 1 else 0 := by
  rw [readWord, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

lemma axis_loss (P : (I → Bool) → ℝ) (i : I) :
    rowLoss P (Pi.single i (1 : K)) 0 = meanBit P id i := by
  unfold rowLoss meanBit
  refine sum_congr rfl fun x _ => ?_
  cases h : x i <;> simp [axis_reads,h,bit]

variable [Fintype K]

def modal (P : (I → Bool) → ℝ) (r : I → K) :=
  (exists_min_image univ (rowLoss P r) univ_nonempty).choose

def bestLoss (P : (I → Bool) → ℝ) (r : I → K) := rowLoss P r (modal P r)

lemma bestLoss_le (P : (I → Bool) → ℝ) (r : I → K) (z : K) :
    bestLoss P r ≤ rowLoss P r z :=
  (exists_min_image univ (rowLoss P r) univ_nonempty).choose_spec.2 z (mem_univ z)

end
end PhasePrices.RankTransport
