import CutOverlaps.SpreadTree

/-! Translation on the clock uses integer levels.
Negative levels carry zero weight. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Dyadic

variable {E L : Type*} [PseudoMetricSpace E] (a : Dyadic E L) (p : Law E)

def scale (h : ℤ) : ℝ := if 0 ≤ h then (2:ℝ)^h.toNat else 0

def read (h : ℤ) := scale h * Cell.scatter p (a.cell h.toNat)

theorem nonnegative_scale (h : ℤ) : 0 ≤ scale h := by
  unfold scale
  split <;> positivity

theorem express (h : ℤ) :
    a.read p h = if 0 ≤ h then a.level p h.toNat else 0 := by
  simp only [read,scale,ite_mul,zero_mul,level]

theorem read_nn (h : ℤ) : 0 ≤ a.read p h := by
  rw [express]
  split <;> [exact a.nonnegative _ _;exact le_rfl]

theorem read_le (h : ℤ) : a.read p h ≤ a.D := by
  rw [express]
  split <;> [exact a.bound _ _;exact a.nn]

theorem sum_read (T : Finset ℤ) :
    ∑ h ∈ T, a.read p h ≤ 2*a.D*p.information := by
  let U := T.filter (0 ≤ ·)
  have one : Set.InjOn Int.toNat (↑U) := by
    intro h hh k hk eq
    have h0 := (mem_filter.mp hh).2
    have k0 := (mem_filter.mp hk).2
    omega
  simp_rw [a.express p]
  rw [←sum_filter]
  have bill := a.total p (U.image Int.toNat)
  rw [sum_image one] at bill
  exact bill

end CutOverlaps.Dictionary.Dyadic
