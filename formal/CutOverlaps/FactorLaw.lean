import CutOverlaps.FactorPanel

/-! A finite law on words may enumerate the same word
several times. Its atom probabilities are independent
of the choice of enumeration. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Law

variable {D : Type*} (p : Law D)

def atom (w : D) := ∑ i, if p.value i = w then p.weight i else 0

def mean (f : D → ℝ) := ∑ i, p.weight i*f (p.value i)

theorem group [Fintype D] (f : D → ℝ) :
    p.mean f = ∑ w, f w * p.atom w := by
  unfold mean atom
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,mul_comm]

end CutOverlaps.Dictionary.Law
