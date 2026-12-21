import CutOverlaps.SplitEntropy

/-! Conditional expectation within one cell of a finite
law, written by its weights. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell

variable {E L : Type*} (p : Law E) (f : E → L)

def part (z : E) (i : Fin p.size) := if f (p.value i) = f z then p.weight i else 0

def size (z : E) := ∑ i, part p f z i

def average (h : E → ℝ) (z : E) :=
  (∑ i, part p f z i*h (p.value i)) / size p f z

theorem nn (z : E) (i : Fin p.size) : 0 ≤ part p f z i := by
  unfold part
  split <;> [exact (p.positive _).le;exact le_rfl]

theorem positive (j : Fin p.size) : 0 < size p f (p.value j) := by
  refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => nn p f (p.value j) i) (mem_univ j))
  simpa only [part,if_true] using p.positive j

theorem same {x y : E} (eq : f x = f y) : part p f x = part p f y := by
  funext i
  simp only [part,eq]

theorem reversible (h : E → ℝ) (i j : Fin p.size) :
    p.weight i * (part p f (p.value i) j*h (p.value j) / size p f (p.value i)) =
      part p f (p.value j) i * (p.weight j*h (p.value j) / size p f (p.value j)) := by
  by_cases eq : f (p.value i) = f (p.value j)
  · have e : size p f (p.value i) = size p f (p.value j) := by
      unfold size
      rw [same p f eq]
    simp only [part,if_pos eq,if_pos eq.symm,e]
  simp only [part,if_neg eq,if_neg (Ne.symm eq),zero_mul,zero_div,mul_zero]

theorem tower (h : E → ℝ) :
    ∑ i, p.weight i * average p f h (p.value i) =
      ∑ i, p.weight i * h (p.value i) := by
  simp_rw [average,sum_div,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [reversible]
  rw [←sum_mul]
  exact mul_div_cancel₀ _ (positive p f j).ne'

end CutOverlaps.Dictionary.Cell
