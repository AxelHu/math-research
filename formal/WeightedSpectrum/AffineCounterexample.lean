import WeightedSpectrum.AffineEvents
import WeightedSpectrum.AffineGap

/-! A concrete counterexample on the interval [0,2]. No invariant
measure, dimension formula or asymptotic entropy estimate is supplied
as an input. -/

noncomputable section
namespace WeightedSpectrum.Affine.Example
open MeasureTheory Filter

instance symbol_prob : IsProbabilityMeasure (model.symbolLaw α) :=
  model.symbolLaw_prob positive.le small.le

def spatial : Measure ℝ := model.imageLaw α

instance spatial_prob : IsProbabilityMeasure spatial := model.imageLaw_prob α

theorem projection_is_stationary : model.Stationary α spatial :=
  model.imageLaw_stationary α positive.le small.le

theorem map_probabilities (n : ℕ) (g : Label) :
    (streamLaw (model.symbolLaw α)).real {z | model.output (model.block n z) = g} =
      model.reference α n g :=
  model.map_mass positive.le small.le n g

theorem counterexample :
    upperDimension spatial ≤ 11/16 ∧
    11/16 < sInf (model.strong α '' Set.Ioi 0) ∧
    11/16 < liminf (model.strong α) atTop :=
  ⟨spatial_upper projection_is_stationary, floor_strict.trans_le infimum_floor,
    floor_strict.trans_le strong_liminf⟩

theorem strict_all :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → upperDimension spatial + ε ≤ model.strong α n :=
  uniform_gap projection_is_stationary

end WeightedSpectrum.Affine.Example
