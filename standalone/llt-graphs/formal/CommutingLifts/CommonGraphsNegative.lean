module
public import CommutingLifts.CommonGraphsObstruction
public import CommutingLifts.CommonGraphsDiagrams

/-!
# Counterexamples to the simultaneous graph expansion at actual tuples of skew diagrams
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

open Cumulants Cumulants.Restrictions
variable {n k : ℕ} (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Use the actual single-cell diagrams, with their tuple order and
blockwise cospin shift. Labels encode all set partitions. -/
theorem Cells.no_expansion (D : Cells (n+1)) (h : Extends D.attacks k) :
    ¬Expansion R (D.observed k) := by
  have he := h.large
  rw [D.observed_eq _ (by omega)]
  exact h.impossible R

theorem no_two_row_rectangle (h : n+1 = 2*k) (hk : 3 ≤ k) :
    ¬Expansion R ((coincident (n+1)).observed k) := by
  rw [full_profile k (by omega),h]
  exact complete_impossible R k hk

/-- Six copies of a single box, all of content zero, and λ = (3,3).
The displayed Schur coefficient uses the ordinary LLT product of the
blocks. The colors track the positions and are pairwise distinct. -/
theorem six_boxes :
    ¬Expansion R (fun c : Labels 6 =>
      Alternant.schurCoeff ![3,3] ((coincident 6).blocks c 2)) := by
  exact no_two_row_rectangle R (n:=5) (k:=3) rfl (by decide)

/-- This is the counting formulation, allowing repeated multigraphs. -/
theorem problem36 :
    ¬Counting (fun c : Labels 6 =>
      Alternant.schurCoeff ![3,3] ((coincident 6).blocks c 2)) :=
  fun h => six_boxes ℤ (h.expand ℤ)

theorem no_family (h : n+1 = 2*k) (hk : 3 ≤ k) :
    ¬Counting ((coincident (n+1)).observed k) :=
  fun e => no_two_row_rectangle ℤ h hk (e.expand ℤ)

end CommonGraphs

end
end CommutingLifts
