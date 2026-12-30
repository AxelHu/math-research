module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Socle rank from intervals in an arbitrary number of degrees

Short strings are indicator functions on a nonempty proper set of degrees.
The only input from the stable category is noncancellation: for every
pair of probes all strings compare the two coordinates in the same
weak direction. The argument uses neither a bound on the precision nor
a particular ordering of the degrees.
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


open Finset

/-- Coordinates here are absolute counts, before fixing the value at a basepoint. -/
structure Intervals (ι : Type*) where
  n : ℕ
  bit : Fin n → ι → ℤ
  range : ∀ i r, bit i r = 0 ∨ bit i r = 1
  nonempty : ∀ i, ∃ r, bit i r = 1
  proper : ∀ i, ∃ r, bit i r = 0
  coherent : ∀ r s, (∀ i, bit i r ≤ bit i s) ∨ ∀ i, bit i s ≤ bit i r

namespace Intervals

variable {ι : Type*} (a : Intervals ι)

def count (r : ι) := ∑ i, a.bit i r

theorem le_iff (r s : ι) : a.count r ≤ a.count s ↔ ∀ i, a.bit i r ≤ a.bit i s := by
  refine ⟨fun h => ?_, fun h => sum_le_sum (fun i _ => h i)⟩
  rcases a.coherent r s with h₁ | h₂
  · exact h₁
  intro i
  by_contra! hlt
  exact (not_lt_of_ge h) (sum_lt_sum (fun j _ => h₂ j) ⟨i, mem_univ _, hlt⟩)

theorem minimum (r : ι) (hr : ∀ s, a.count r ≤ a.count s) : a.count r = 0 := by
  apply sum_eq_zero
  intro i _
  obtain ⟨s,hs⟩ := a.proper i
  have hh := (a.le_iff r s).mp (hr s) i
  rcases a.range i r with h | h <;> omega

theorem maximum (r : ι) (hr : ∀ s, a.count s ≤ a.count r) : a.count r = (a.n : ℤ) := by
  have eq : ∀ i, a.bit i r = 1 := by
    intro i
    obtain ⟨s,hs⟩ := a.nonempty i
    have hh := (a.le_iff s r).mp (hr s) i
    rcases a.range i r with h | h <;> omega
  simp [count, eq]

def normalize (base r : ι) := a.count r - a.count base

end Intervals

/-- The free strings occur only in the terminal module. -/
structure ChainProfile (ι J : Type*) [Fintype ι] [Fintype J] where
  step : J → Intervals ι
  terminal : Intervals ι
  free : ℕ
  base : ι
  classes : ∀ r, ∑ j, (step j).normalize base r = terminal.normalize base r
  dimensions : ∑ r, ∑ j, (step j).count r = ∑ r, (terminal.count r + free)

namespace ChainProfile

variable {ι J : Type*} [Fintype ι] [Fintype J] (c : ChainProfile ι J)

lemma balance (r : ι) :
    ∑ j, (c.step j).count r = c.terminal.count r + c.free := by
  have hdiff (s : ι) : (∑ j, (c.step j).count s) - (c.terminal.count s + c.free) =
      (∑ j, (c.step j).count c.base) - (c.terminal.count c.base + c.free) := by
    have h := c.classes s
    simp only [Intervals.normalize, sum_sub_distrib] at h
    omega
  rcases lt_trichotomy (∑ j, (c.step j).count r) (c.terminal.count r + c.free) with hl | he | hg
  · have h (s : ι) : (∑ j, (c.step j).count s) < c.terminal.count s + c.free := by
      have := (hdiff s).trans (hdiff r).symm
      omega
    exact False.elim ((ne_of_lt (sum_lt_sum (fun i _ => (h i).le)
      ⟨r, mem_univ _, h r⟩)) c.dimensions)
  · exact he
  · have h (s : ι) : c.terminal.count s + c.free < ∑ j, (c.step j).count s := by
      have := (hdiff s).trans (hdiff r).symm
      omega
    exact False.elim ((ne_of_lt (sum_lt_sum (fun i _ => (h i).le)
      ⟨r, mem_univ _, h r⟩)) c.dimensions.symm)

def rank (c : ChainProfile ι J) := (c.terminal.n : ℤ) + c.free

/-- Evaluate the rank using any maximizing and minimizing coordinates. -/
theorem rank_at (hi : ι) (lo : J → ι)
    (hhi : ∀ r, c.terminal.normalize c.base r ≤ c.terminal.normalize c.base hi)
    (hlo : ∀ j r, (c.step j).normalize c.base (lo j) ≤ (c.step j).normalize c.base r) :
    c.rank = c.terminal.normalize c.base hi -
      ∑ j, (c.step j).normalize c.base (lo j) := by
  have hi_eq : c.terminal.count hi = c.terminal.n := by
    apply Intervals.maximum
    intro r
    have := hhi r
    unfold Intervals.normalize at this
    omega
  have lo_eq (j : J) : (c.step j).count (lo j) = 0 := by
    apply Intervals.minimum
    intro r
    have := hlo j r
    unfold Intervals.normalize at this
    omega
  simp only [rank, Intervals.normalize, sum_sub_distrib, hi_eq, lo_eq, sum_const_zero,
    c.balance c.base]
  omega

end ChainProfile

end
end PhasePrices.Splitting
