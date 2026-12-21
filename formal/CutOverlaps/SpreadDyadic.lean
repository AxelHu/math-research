import CutOverlaps.SpreadCost

/-! A single nested grid with a dyadic diameter bound.
The factor two in the information budget comes from
summing the geometric charges along one path. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary

structure Dyadic (E L : Type*) [PseudoMetricSpace E] where
  cell : ℕ → E → L
  D : ℝ
  nn : 0 ≤ D
  finer : ∀ n x y, cell (n+1) x = cell (n+1) y → cell n x = cell n y
  small : ∀ n x y, cell n x = cell n y → (2:ℝ)^n * dist x y ≤ D

namespace Dyadic

variable {E L : Type*} [PseudoMetricSpace E] (a : Dyadic E L)
    (p : Law E) (i : Fin p.size)

def charge (n : ℕ) := (2:ℝ)^n * Cell.moment p (a.cell n) (p.value i)

def price (n : ℕ) := bits (Cell.size p (a.cell n) (p.value i))

theorem positive (n : ℕ) : 0 ≤ a.charge p i n :=
  mul_nonneg (by positivity) (Cell.nonneg p _ _)

theorem single (n : ℕ) : a.charge p i n ≤ a.D :=
  Cell.upper p i fun _ h => a.small n _ _ h.symm

theorem step (n : ℕ) :
    2 * a.charge p i n ≤ a.charge p i (n+1) +
      2*a.D*(a.price p i (n+1)-a.price p i n) := by
  have h := Cell.paid p i (by positivity : 0 ≤ (2:ℝ)^n) a.nn (a.finer n)
    (fun _ eq => a.small n _ _ eq.symm)
  unfold charge price
  rw [pow_succ]
  linarith only [h]

theorem path (n : ℕ) :
    ∑ k ∈ range n, a.charge p i k ≤ a.charge p i n + 2*a.D*a.price p i n := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty]
    exact add_nonneg (a.positive p i _) (mul_nonneg (mul_nonneg (by norm_num) a.nn)
      (bits_nonneg (Cell.positive p _ i).le (Cell.unit p _ _)))
  | succ n h =>
    rw [sum_range_succ]
    linarith only [h,a.step p i n]

end Dyadic
end CutOverlaps.Dictionary
