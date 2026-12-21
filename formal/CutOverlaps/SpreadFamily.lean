import CutOverlaps.SpreadInteger

/-! Dispersion from a finite family of grids. The
height and the total budget hold on every finite law,
without a support restriction. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Dyadic

variable {E L G : Type*} [PseudoMetricSpace E] [Fintype G]
    (a : G → Dyadic E L) (p : Law E)

def dispersion (h : ℤ) := ∑ θ, (a θ).read p h

def width := ∑ θ, (a θ).D

theorem width_nn : 0 ≤ width a := sum_nonneg fun θ _ => (a θ).nn

theorem nn_dispersion (h : ℤ) : 0 ≤ dispersion a p h :=
  sum_nonneg fun θ _ => (a θ).read_nn p h

theorem uniform (h : ℤ) : dispersion a p h ≤ width a :=
  sum_le_sum fun θ _ => (a θ).read_le p h

theorem budget (T : Finset ℤ) :
    ∑ h ∈ T, dispersion a p h ≤ 2*width a*p.information := by
  unfold dispersion width
  rw [sum_comm,mul_sum,sum_mul]
  exact sum_le_sum fun θ _ => (a θ).sum_read p T

theorem summable : Summable (dispersion a p) :=
  summable_of_sum_le (nn_dispersion a p) (budget a p)

end CutOverlaps.Dictionary.Dyadic
