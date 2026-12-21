import CutOverlaps.Exterior
import CutOverlaps.CellProjection
import CutOverlaps.CellInfo

/-! Conditioning on an actual observation by taking the infimum
over all its finite measurable readings. No generating family
or choice of grids enters this definition. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps
open Cells

structure Observation (Ω X : Type*) [MeasurableSpace Ω] [MeasurableSpace X] where
  value : Ω → X
  measurable : Measurable value

namespace Observation

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Y : Observation Ω X)

def read (R : Cells X) := R.read Y.measurable

theorem combine (R S : Cells X) : Y.read (R.pair S) = (Y.read R).pair (Y.read S) :=
  Cells.ext fun _ => preimage_inter

variable (μ : Measure Ω) [IsFiniteMeasure μ] (P Q : Cells Ω)

def given (R : Cells X) := entropy μ univ P (Q.pair (Y.read R))

def cost := sInf (range (Y.given μ P Q))

theorem cost_nonneg : 0 ≤ Y.cost μ P Q := by
  have live : (range (Y.given μ P Q)).Nonempty := ⟨_,mem_range_self (blank X)⟩
  refine le_csInf live ?_
  rintro z ⟨R,rfl⟩
  exact entropy_nonneg μ MeasurableSet.univ _ _

theorem cost_le (R : Cells X) :
    Y.cost μ P Q ≤ entropy μ univ P (Q.pair (Y.read R)) := by
  have bdd : BddBelow (range (Y.given μ P Q)) := by
    refine ⟨0,?_⟩
    rintro z ⟨S,rfl⟩
    exact entropy_nonneg μ MeasurableSet.univ _ _
  exact csInf_le bdd (mem_range_self R)

omit [IsFiniteMeasure μ] in
theorem near_cost {ε : ℝ} (h : 0 < ε) :
    ∃ R : Cells X, entropy μ univ P (Q.pair (Y.read R)) < Y.cost μ P Q + ε := by
  have live : (range (Y.given μ P Q)).Nonempty := ⟨_,mem_range_self (blank X)⟩
  obtain ⟨_,⟨R,rfl⟩,lt⟩ := exists_lt_of_csInf_lt live
    (show Y.cost μ P Q < Y.cost μ P Q + ε from lt_add_of_pos_right _ h)
  exact ⟨R,lt⟩

omit [IsFiniteMeasure μ] in
theorem le_cost {a : ℝ}
    (h : ∀ R : Cells X, a ≤ entropy μ univ P (Q.pair (Y.read R))) : a ≤ Y.cost μ P Q := by
  have live : (range (Y.given μ P Q)).Nonempty := ⟨_,mem_range_self (blank X)⟩
  refine le_csInf live ?_
  rintro _ ⟨R,rfl⟩
  exact h R

end Observation
end CutOverlaps
