import CutOverlaps.GroupGainSpelling
import CutOverlaps.LineStatement
import CutOverlaps.FiniteAngles
import CutOverlaps.RadialBands

/-! Geometric input for the finite angular experiment. The gain
constant is fixed before the number of groups is chosen. The hidden
and visible block lengths may then depend on the precision. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
namespace CutOverlaps.GroupGain
open Components Angles Phase Line

variable {U : Type*} [MeasurableSpace U] {l : ℕ}

scoped instance wordProb (p : Process U) (b : ℕ) : IsProbabilityMeasure (marginal p b) :=
  Measure.isProbabilityMeasure_map (measurable_block 0 b).aemeasurable

variable [MeasurableSingletonClass U] [Fintype U] [Nonempty U] {f : U → ℝ → ℝ}

def Hypothesis (r : Realized f segment Unit) (p : Process U) (W : Bool → Word U l) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ D : ℕ, ∀ᶠ L : ℕ in atTop,
      ∃ b : ℕ, b ≤ D*L ∧ ∃ Z : (Word U b × Word U b) → Bool → Word U b → ℝ,
          (∀ a, Increment (marginal p b) L δ c (fun x => Z a false x - Z a true x)) ∧
          (∀ y (u v : Groups U b n), u.1 = v.1 →
            dist (TestGeometry.product f (spell W n u) (r.observation.point y))
              (TestGeometry.product f (spell W n v) (r.observation.point y)) ≤ period L) ∧
          (∀ y, ∃ shift : (Fin n → Mark U b) → ℝ, ∀ w : Groups U b n,
            |(modulus ℝ).vector r.observation y (spell W n w) () -
              (selected Z n w + shift w.1)| ≤ period L)

end CutOverlaps.GroupGain
