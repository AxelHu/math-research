import CutOverlaps.PairCosetPrice

/-! On a space of dimension at most one, all linear factors commute.
No isometry hypothesis is needed for this part. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def lineSteps (U : A → Module.End ℝ E) (dim : finrank ℝ E ≤ 1) :
    CommutingSteps U Unit ℝ := by
  let x := (finrank_le_one_iff.mp dim).choose
  have all : ∀ y : E, ∃ c : ℝ, c • x = y := (finrank_le_one_iff.mp dim).choose_spec
  choose scalar hs using all
  refine ⟨(),fun _ _ => (),fun k => scalar (U k.2 x),fun z _ => z • LinearMap.id,?_,?_⟩
  · dsimp only
    rw [one_smul]
    rfl
  intro z i a
  apply LinearMap.ext
  intro y
  change z • U a y = (z * scalar (U a x)) • y
  conv_lhs => rw [←hs y,map_smul,←hs (U a x),smul_comm (scalar y),hs y]
  rw [mul_smul]


end CutOverlaps.Dictionary.MetricCode
