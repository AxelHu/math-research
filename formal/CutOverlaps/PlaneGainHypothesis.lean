import CutOverlaps.GroupGainHypothesis
import CutOverlaps.StepPlaneInput

/-! Interface for planar groups. The number of turns needed to return
to the principal logarithm may depend on the chosen number of groups
but must be bounded independently of the observation precision. -/

noncomputable section
open MeasureTheory Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.PlaneGain
open Components Angles Phase GroupGain

def selected {A B : Type*} (Z : A → Bool → B → ℂ) (n : ℕ) (w : Draw A B n) : ℂ :=
  ∑ i, Z (w.1 i).1 (w.1 i).2 (w.2 i)

universe u
variable {E : Set ℂ} {U : Type u} [MeasurableSpace U] [MeasurableSingletonClass U]
    [Fintype U] [Nonempty U] {f : U → ℂ → ℂ} {l : ℕ}

def Hypothesis (r : Realized f E Bool) (p : Process U) (W : Bool → Word U l) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ D M : ℕ, ∀ᶠ L : ℕ in atTop,
      ∃ b : ℕ, b ≤ D*L ∧ ∃ Z : (Word U b × Word U b) → Bool → Word U b → ℂ,
          (∀ a, PlaneIncrement (marginal p b) L δ c (fun x => Z a false x - Z a true x)) ∧
          (∀ y (u v : Groups U b n), u.1 = v.1 →
            dist (TestGeometry.product f (spell W n u) (r.observation.point y))
              (TestGeometry.product f (spell W n v) (r.observation.point y)) ≤ period L) ∧
          (∀ y, ∃ shift : (Fin n → Mark U b) → ℂ, ∀ w : Groups U b n,
            ∃ k : ℤ, |k| ≤ (M : ℤ) ∧
              dist (Complex.log (deriv (TestGeometry.product f (spell W n w))
                (r.observation.point y)))
                (selected Z n w + shift w.1 + (k : ℂ) * (2 * Real.pi * Complex.I)) ≤ period L)

end CutOverlaps.PlaneGain
