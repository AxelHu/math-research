import CutOverlaps.BookCounts

/-! External hypotheses on the dispersion. The admissible
class can be restricted, for example to laws in the unit
ball. The probabilistic input concerns only ordinary sums
of independent draws. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary

variable {E : Type*} [AddCommMonoid E] {m : ℕ}

def overlap (d : Law E → ℤ → ℝ) (p q : Law E) :=
  ∑' h : ℤ, Real.sqrt (d p h * d q h)

def collisions (d : Law E → ℤ → ℝ) (p : Fin m → Law E) :=
  ∑ i, ∑ j, if i < j then overlap d (p i) (p j) else 0

structure Gauge (E : Type*) [AddCommMonoid E] where
  valid : Law E → Prop
  d : Law E → ℤ → ℝ
  K : ℝ
  large : 1 ≤ K
  nn : ∀ p, valid p → ∀ h, 0 ≤ d p h
  height : ∀ p, valid p → ∀ h, d p h ≤ K
  mass : ∀ p, valid p → ∀ T : Finset ℤ, ∑ h ∈ T, d p h ≤ K*p.information
  C : ℕ → ℝ
  cost : ∀ m, 1 ≤ C m
  adding : ∀ m, 0 < m → ∀ p : Fin m → Law E, (∀ i, valid (p i)) →
    ∑ i, (p i).information ≤ sumEntropy p + C m * (1 + collisions d p)

namespace Gauge
variable (g : Gauge E)

def spend (p : Law E) (A : Finset ℤ) := ∑ h ∈ A, g.d p h

def tail (p : Law E) (A : Finset ℤ) :=
  ∑' h : ℤ, if h ∈ A then 0 else g.d p h

theorem tail_nn {p : Law E} (ok : g.valid p) (A : Finset ℤ) :
    0 ≤ g.tail p A :=
  tsum_nonneg fun h => by split <;> [exact le_rfl;exact g.nn p ok h]

theorem outside {p : Law E} (ok : g.valid p) (A T : Finset ℤ) :
    ∑ h ∈ T, (if h ∈ A then 0 else g.d p h) ≤ g.tail p A := by
  have nn (h) : 0 ≤ if h ∈ A then 0 else g.d p h := by
    split <;> [exact le_rfl;exact g.nn p ok h]
  have bounded (U : Finset ℤ) :
      ∑ h ∈ U, (if h ∈ A then 0 else g.d p h) ≤ g.K*p.information := by
    refine le_trans (sum_le_sum ?_) (g.mass p ok U)
    intro h _
    split <;> [exact g.nn p ok h;exact le_rfl]
  exact (summable_of_sum_le nn bounded).sum_le_tsum T fun h _ => nn h

theorem inside {p : Law E} (ok : g.valid p) (A T : Finset ℤ) :
    ∑ h ∈ T, (if h ∈ A then g.d p h else 0) ≤ g.spend p A := by
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun h _ _ => g.nn p ok h)

end Gauge
end CutOverlaps.Dictionary
