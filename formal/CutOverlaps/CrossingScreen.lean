import CutOverlaps.CrossingPrefix

/-! Nested row histories completed to the first crossing. The extra
information is a genuine stopping prefix, while the score is still
issued from the old unmarked row history and a trial multiplier. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (j : Fin m)

variable [Nonempty A] (θ : K → Fin 3)

def screened (h : ℕ) := (a.openRow s c q θ j h).pair (label (a.ticket s c q j h))

theorem screened_at (h : ℕ) (x y : Samples q) :
    y ∈ (a.screened s c q j θ h).atPoint x ↔
      y ∈ (rowPrefix q j (a.crossing s c q j h x)).atPoint x ∧
      a.tag s c q θ j y (a.localTime s c q j h x) =
      a.tag s c q θ j x (a.localTime s c q j h x) := by
  constructor
  · intro hy
    exact ⟨(ticket_iff hy.1.1).mp hy.2,open_tag hy.1⟩
  rintro ⟨pre,eq⟩
  refine ⟨⟨pre.1,?_⟩,(ticket_iff pre.1).mpr pre⟩
  change a.tag s c q θ j y (a.localTime s c q j h y) = _
  rwa [prefix_start pre]

theorem screened_nested {h u : ℕ} (le : h ≤ u) :
    (a.screened s c q j θ u).refines (a.screened s c q j θ h) := by
  intro x y hy
  have pre := ((a.screened_at s c q j θ u x y).mp hy).1
  exact ⟨open_nested le x hy.1,(ticket_iff pre.1).mpr
    (prefix_nested (a.crossing_mono s c q j le x) x pre)⟩

def crossingRow : a.RowFiltration s c q θ j where
  cells := a.screened s c q j θ
  earlier _ _ le := a.screened_nested s c q j θ le
  reveals _ _ _ h := h.1

end CutOverlaps.Dictionary.Layout
