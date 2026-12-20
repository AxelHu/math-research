import WeightedSpectrum.AffineUnit

/-! The traditional formulation with floor on all of the real line
and a sum over every integer grid index. This also records the literal
iid event probabilities before any change of coordinates. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Filter Finset MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def gridMass (p : Measure Ω) (π : Ω → ℝ) (t : ℕ) (j : ℤ) : ℝ :=
  p.real {ω | ⌊(2 : ℝ)^t * π ω⌋ = j}

def gridEntropy (p : Measure Ω) (π : Ω → ℝ) (t : ℕ) : ℝ :=
  bits (∑' j : ℤ, (gridMass p π t j)^((17 : ℝ)⁻¹)) / (1 - (17 : ℝ)⁻¹)

omit [MeasurableSpace Ω] in
theorem grid_index {π : Ω → ℝ} (hr : ∀ ω, π ω ∈ Set.Icc (0 : ℝ) 2)
    (t : ℕ) (ω : Ω) :
    (⌊(2 : ℝ)^t * π ω⌋₊ : ℤ) = ⌊(2 : ℝ)^t * π ω⌋ :=
  Int.natCast_floor_eq_floor (mul_nonneg (by positivity) (hr ω).1)

theorem grid_dyadic (p : Measure Ω) {π : Ω → ℝ} (hm : Measurable π)
    (hr : ∀ ω, π ω ∈ Set.Icc (0 : ℝ) 2) (t j : ℕ) :
    gridMass p π t (j : ℤ) = dyadic (p.map π) t j := by
  have he : {ω | ⌊(2 : ℝ)^t * π ω⌋ = (j : ℤ)} = π ⁻¹' System.cell (2^t) j := by
    ext ω
    change ⌊(2 : ℝ)^t * π ω⌋ = (j : ℤ) ↔ ⌊(2 : ℝ)^t * π ω⌋₊ = j
    rw [← grid_index hr, Nat.cast_inj]
  rw [gridMass, dyadic, measureReal_def, measureReal_def, Measure.map_apply hm
    (System.measurable_cell _ _), he]

theorem grid_renyi (p : Measure Ω) {π : Ω → ℝ} (hm : Measurable π)
    (hr : ∀ ω, π ω ∈ Set.Icc (0 : ℝ) 2) (t : ℕ) :
    gridEntropy p π t = renyi (p.map π) t := by
  let A := (bins t).image (fun j : ℕ => (j : ℤ))
  have hz (j : ℤ) (hj : j ∉ A) : root (gridMass p π t j) = 0 := by
    have he : {ω | ⌊(2 : ℝ)^t * π ω⌋ = j} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hω
      exact hj (mem_image.mpr ⟨_, in_bins (hr ω) t, (grid_index hr t ω).trans hω⟩)
    rw [root, gridMass, he, measureReal_empty, Real.zero_rpow (by norm_num)]
  have ha : (∑' j : ℤ, root (gridMass p π t j)) = powerSum (p.map π) t := by
    rw [tsum_eq_sum hz, show A = (bins t).image (fun j : ℕ => (j : ℤ)) from rfl,
      sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
    exact sum_congr rfl fun j _ => congrArg root (grid_dyadic p hm hr t j)
  exact congrArg (fun x => bits x / (1 - (17 : ℝ)⁻¹)) ha

namespace Example

theorem grid_upper :
    limsup (fun t : ℕ => gridEntropy (streamLaw (model.symbolLaw α)) model.unitCode t / t)
      atTop ≤ 11/16 := by
  have hm : Measurable model.unitCode := model.code_measurable.div_const 2
  have hr : ∀ z, model.unitCode z ∈ Set.Icc (0 : ℝ) 2 :=
    fun z => ⟨(model.unit_range z).1, (model.unit_range z).2.trans (by norm_num)⟩
  simp only [grid_renyi _ hm hr]
  exact unit_projection_upper

theorem grid_strict :
    limsup (fun t : ℕ => gridEntropy (streamLaw (model.symbolLaw α)) model.unitCode t / t)
      atTop < sInf (model.strong α '' Set.Ioi 0) :=
  grid_upper.trans_lt (floor_strict.trans_le infimum_floor)

end Example
end WeightedSpectrum.Affine
