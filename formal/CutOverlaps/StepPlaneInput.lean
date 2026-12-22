import CutOverlaps.HistoryPlaneSignal

/-! A planar growth test at mesh 2^(-L). The independent noise can
have any finite alphabet. Its support need not fit in a box of a
prescribed size. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts Filter
namespace CutOverlaps.GroupGain
open Dictionary Phase

def planeBin (L : ℕ) (z : ℂ) : ℤ × ℤ := (bin L z.re, bin L z.im)

universe u
variable {B : Type u} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]

def PlaneIncrement (Q : Measure B) [IsProbabilityMeasure Q] (L : ℕ) (δ c : ℝ)
    (Δ : B → ℂ) : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (x : Y → ℤ × ℤ),
    Dictionary.price μ x ≤ (2-δ)*L →
    Dictionary.price μ x + c*L ≤
      Dictionary.price (μ.prod Q) (fun t => x t.1 + planeBin L (Δ t.2))

end CutOverlaps.GroupGain

namespace CutOverlaps.Step
open TestGeometry GroupGain

universe u
variable {A : Type u} [Nonempty A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : A → ℂ → ℂ} {Z : Set ℂ}

def Planar.Increments (q : Planar f Z) (p : Process A) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ᶠ L : ℕ in atTop,
    ∀ b : ℕ, C*(L+1) ≤ b → ∀ W : Word A b, ∀ x ∈ Z,
      PlaneIncrement (Angles.marginal p b) L δ c (fun v => q.signal W (product f v x))

end CutOverlaps.Step
