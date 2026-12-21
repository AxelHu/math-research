import CutOverlaps.SpreadMass

/-! The unnormalised distance bill on a parent cell
splits into the child bill and the discarded mass times
a bound for the parent diameter. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell

variable {E L : Type*} [PseudoMetricSpace E] (p : Law E)
    {f g : E → L} {D s : ℝ} {z : E}

theorem peel_one (finer : ∀ x y, g x = g y → f x = f y)
    (wide : ∀ x, f x = f z → s*dist z x ≤ D) (i : Fin p.size) :
    s*(part p f z i*dist z (p.value i)) ≤ s*(part p g z i*dist z (p.value i)) +
      (part p f z i - part p g z i)*D := by
  by_cases eg : g (p.value i) = g z
  · simp only [part,if_pos eg,if_pos (finer _ _ eg),sub_self,zero_mul,add_zero,le_refl]
  by_cases ef : f (p.value i) = f z
  · simp only [part,if_pos ef,if_neg eg,zero_mul,mul_zero,zero_add,sub_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wide _ ef) (p.positive i).le
  simp only [part,if_neg eg,if_neg ef,zero_mul,mul_zero,sub_self,zero_add,le_refl]

theorem peel (finer : ∀ x y, g x = g y → f x = f y)
    (wide : ∀ x, f x = f z → s*dist z x ≤ D) :
    s*(∑ i,part p f z i*dist z (p.value i)) ≤
      s*(∑ i,part p g z i*dist z (p.value i)) + (size p f z-size p g z)*D := by
  rw [size,size,←sum_sub_distrib,sum_mul,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => peel_one p finer wide i

theorem nonneg (f : E → L) (i : Fin p.size) : 0 ≤ moment p f (p.value i) :=
  div_nonneg (sum_nonneg fun j _ => mul_nonneg (nn p f _ j) dist_nonneg)
    (positive p f i).le

end CutOverlaps.Dictionary.Cell
