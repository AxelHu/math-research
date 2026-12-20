import SliceOscillations.Transfer.Tests

/-! Inclusion and exclusion handles finite unions, including boundaries
and full overlap of the offset intervals. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Unions

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Hopf Sections Cover Tests

theorem ind_union (A B : Set Space) : ind (A ∪ B) + ind (A ∩ B) = ind A + ind B := by
  classical
  funext z
  by_cases a : z ∈ A <;> by_cases b : z ∈ B <;> simp [ind,a,b]

theorem add {A B : Set Space} (a : IsCompact A) (b : IsCompact B) (n : ℕ) (z : Space) :
    D (A ∪ B) n z + D (A ∩ B) n z = D A n z + D B n z := by
  let x := turn z.1 n
  have m : width (A ∪ B) x + width (A ∩ B) x = width A x + width B x := by
    unfold width
    rw [preimage_union,preimage_inter]
    exact measureReal_union_add_inter (measurable_prodMk_left b.measurableSet)
      (section_finite a x) (section_finite b x)
  have i := congrArg (fun f => S n f z) (ind_union A B)
  simp only [map_add,Pi.add_apply] at i
  unfold D
  linear_combination i - S n (ind ref) z * m

theorem pair {A B : Set Space} (a : IsCompact A) (b : IsCompact B)
    (u : Model A) (v : Model B) (w : Model (A ∩ B)) : Model (A ∪ B) := by
  intro z h
  have p := ((u z h).add (v z h)).sub (w z h)
  simp only [add_zero,sub_zero] at p
  exact p.congr' (Eventually.of_forall fun n => by linarith [add a b n z])

theorem finite {ι : Type*} (J : Finset ι) (B : ι → Set Space) (h : ∀ i, Box (B i)) :
    Model (⋃ i ∈ J, B i) := by
  classical
  induction J using Finset.induction_on generalizing B with
  | empty =>
    simpa using Tests.empty
  | @insert i J _ ih =>
    rw [Finset.set_biUnion_insert]
    apply pair (h i).compact (compact_union J B h) (rectangle (h i)) (ih B h)
    rw [inter_iUnion₂]
    exact ih (fun j => B i ∩ B j) (fun j => (h i).inter (h j))

end SliceOscillations.Transfer.Unions
