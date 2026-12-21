import CutOverlaps.OddsEvent

/-! The two endpoint conventions are complementary
under reflection. In particular, atoms that lie on a
threshold enter precisely the closed branch. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Odds

def before (b : Bool) (s t : ℝ) := if b then s ≤ t else s < t

@[simp] theorem closed (s t : ℝ) : before true s t ↔ s ≤ t := by simp [before]
@[simp] theorem opened (s t : ℝ) : before false s t ↔ s < t := by simp [before]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (C : Set Ω)

def cdf (U : Ω → ℝ) (b : Bool) (t : ℝ) := μ.real (C ∩ {x | before b (U x) t})

theorem cdf_yes (U : Ω → ℝ) (t : ℝ) :
    cdf μ C U true t = μ.real (C ∩ {x | U x ≤ t}) := by simp [cdf]

theorem cdf_nn (U : Ω → ℝ) (b : Bool) (t : ℝ) :
    0 ≤ cdf μ C U b t := measureReal_nonneg

theorem cdf_le [IsFiniteMeasure μ] (U : Ω → ℝ) (b : Bool) (t : ℝ) :
    cdf μ C U b t ≤ μ.real C := measureReal_mono inter_subset_left

theorem complement [MeasurableSingletonClass Ω] [Finite Ω] [IsFiniteMeasure μ]
    (U : Ω → ℝ) (t : ℝ) :
    cdf μ C (-U) false (-t) = μ.real C - cdf μ C U true t := by
  have eq : {x | before false ((-U) x) (-t)} = {x | U x ≤ t}ᶜ := by
    ext
    simp
  rw [cdf_yes,cdf,eq]
  linarith only [totals μ C {x | U x ≤ t}]

def forecast (U V : Ω → ℝ) (t : ℝ) (x : Ω) :=
  quote (μ.real C) (cdf μ C U true t) (cdf μ C (-V) true (t - (U x + V x))) (U x ≤ t)

end CutOverlaps.Dictionary.Odds
