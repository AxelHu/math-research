import CutOverlaps.SpreadPeel

/-! The relative loss of parent mass is bounded by the
increment of the cell information in bits. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Cell

variable {E L : Type*} [PseudoMetricSpace E] (p : Law E)
    {f g : E → L} {D s : ℝ}

theorem cancel (f : E → L) (i : Fin p.size) (s : ℝ) :
    s*moment p f (p.value i)*size p f (p.value i) =
      s*(∑ j,part p f (p.value i) j*dist (p.value i) (p.value j)) := by
  rw [moment,average,mul_assoc,div_mul_cancel₀ _ (positive p f i).ne']

theorem paid (i : Fin p.size) (hs : 0 ≤ s) (hd : 0 ≤ D)
    (finer : ∀ x y, g x = g y → f x = f y)
    (wide : ∀ x, f x = f (p.value i) → s*dist (p.value i) x ≤ D) :
    s*moment p f (p.value i) ≤ s*moment p g (p.value i) +
      D*(bits (size p g (p.value i)) - bits (size p f (p.value i))) := by
  have pf := positive p f i
  have smaller := shrink p (p.value i) finer
  have fee := mul_le_mul_of_nonneg_left (price_drop (positive p g i) smaller) hd
  refine le_trans ?_ (add_le_add le_rfl fee)
  apply le_of_mul_le_mul_right _ pf
  rw [add_mul,mul_assoc D,sub_mul,one_mul,div_mul_cancel₀ _ pf.ne']
  have h := peel p finer wide
  rw [←cancel p f i,←cancel p g i,mul_comm (_-_) D] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left smaller
    (mul_nonneg hs (nonneg p g i))) le_rfl)

theorem upper (i : Fin p.size)
    (wide : ∀ x, f x = f (p.value i) → s*dist (p.value i) x ≤ D) :
    s*moment p f (p.value i) ≤ D := by
  apply le_of_mul_le_mul_right _ (positive p f i)
  rw [cancel,size,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases eq : f (p.value j) = f (p.value i)
  · rw [mul_left_comm,mul_comm D]
    exact mul_le_mul_of_nonneg_left (wide _ eq) (nn p f _ j)
  simp only [part,if_neg eq,zero_mul,mul_zero,le_refl]

end CutOverlaps.Dictionary.Cell
