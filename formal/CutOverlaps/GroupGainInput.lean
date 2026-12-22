import CutOverlaps.BookDraws
import CutOverlaps.GridDigit

/-! Input to the entropy doubling argument on the real line.  The
independent noise may be taken on the grid.  Its alphabet may be
arbitrarily large, but only finitely many values are needed. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open Dictionary Cells Phase

universe u
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

abbrev bin (L : ℕ) (x : ℝ) : ℤ := ⌊x / period L⌋

def H (μ : Measure X) [IsFiniteMeasure μ] (L : ℕ) (f : X → ℝ) : ℝ :=
  Dictionary.price μ (fun x => bin L (f x))

variable {B : Type u} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]

def Increment (Q : Measure B) [IsProbabilityMeasure Q] (L : ℕ) (δ c : ℝ)
    (Δ : B → ℝ) : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (x : Y → ℤ),
    Dictionary.price μ x ≤ (1-δ)*L →
    Dictionary.price μ x + c*L ≤ Dictionary.price (μ.prod Q) (fun t => x t.1 + bin L (Δ t.2))

theorem H_on_grid (μ : Measure X) [IsFiniteMeasure μ] (L : ℕ) (x : X → ℤ) :
    H μ L (fun t => (x t:ℝ) * period L) = Dictionary.price μ x := by
  simp [H,bin,mul_div_cancel_right₀ _ (period_pos L).ne']

theorem H_add_grid (μ : Measure X) [IsFiniteMeasure μ] (L : ℕ) (x : X → ℤ) (f : X → ℝ) :
    H μ L (fun t => (x t:ℝ) * period L + f t) =
      Dictionary.price μ (fun t => x t + bin L (f t)) := by
  simp [H,bin,add_div,mul_div_cancel_right₀ _ (period_pos L).ne',Int.floor_intCast_add]

end CutOverlaps.GroupGain
