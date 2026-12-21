import CutOverlaps.SplitCell

/-! The conditional mean distance in a parent cell gives
one cost function which bounds the dispersion in every
subdistribution supported by the parent. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell

variable {E L : Type*} (p : Law E) (f : E → L)

theorem compare (j : Fin p.size) (a b : E → ℝ)
    (le : ∀ i, f (p.value i) = f (p.value j) → a (p.value i) ≤ b (p.value i)) :
    average p f a (p.value j) ≤ average p f b (p.value j) := by
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (positive p f j).le
  intro i _
  by_cases eq : f (p.value i) = f (p.value j)
  · exact mul_le_mul_of_nonneg_left (le i eq) (nn p f _ _)
  simp only [part,if_neg eq,zero_mul,le_refl]

theorem constant (j : Fin p.size) (c : ℝ) :
    average p f (fun _ => c) (p.value j) = c := by
  rw [average,←sum_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (positive p f j).ne'

theorem add (x : E) (a b : E → ℝ) :
    average p f (fun z => a z + b z) x = average p f a x + average p f b x := by
  simp only [average,mul_add,sum_add_distrib,add_div]

theorem fixed {x y : E} (eq : f x = f y) (a : E → ℝ) :
    average p f a x = average p f a y := by
  unfold average size
  rw [same p f eq]

variable [PseudoMetricSpace E]

def moment (x : E) := average p f (dist x) x

def scatter := ∑ i, p.weight i * moment p f (p.value i)

theorem anchor (i j : Fin p.size) (eq : f (p.value i) = f (p.value j)) :
    dist (p.value i) (p.value j) ≤
      moment p f (p.value i) + moment p f (p.value j) := by
  have le := compare p f i (fun _ => dist (p.value i) (p.value j))
    (fun z => dist (p.value i) z + dist (p.value j) z)
    (fun k _ => dist_triangle_right _ _ _)
  rw [constant,add, fixed p f eq (dist (p.value j))] at le
  exact le

theorem local_bound (q : Law E) (support : ∀ i, ∃ j, q.value i = p.value j)
    (i : Fin q.size) :
    moment q f (q.value i) ≤
      moment p f (q.value i) + average q f (moment p f) (q.value i) := by
  have le := compare q f i (dist (q.value i))
    (fun z => moment p f (q.value i) + moment p f z)
  rw [add,constant] at le
  refine le ?_
  intro k same
  obtain ⟨a,ha⟩ := support i
  obtain ⟨b,hb⟩ := support k
  rw [ha,hb] at same ⊢
  exact anchor p f a b same.symm

end CutOverlaps.Dictionary.Cell
