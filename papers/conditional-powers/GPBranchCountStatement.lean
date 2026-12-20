import ConditionalPowers.GPMultiplicity

/-! The three conclusions restated using the grid, address cylinders,
real coordinate projection, scalar density and conditional distribution. -/

noncomputable section
namespace ConditionalPowers.GPBranchCountStatement

open Set Filter Topology MeasureTheory Measure ProbabilityTheory GaussianPins
open scoped ENNReal

def fibre (v : Circle) (y : ℝ) := tiny.attractor ∩ project v ⁻¹' {y}

def hits (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n → Fin 169 =>
    (fibre v y ∩ U ∩ (tiny.wordMap n w '' tiny.attractor)).Nonempty).card

def normalized (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :=
  ENNReal.ofReal ((125/169 : ℝ)^n) * (hits v y U n : ℝ≥0∞)

def tail (v : Circle) (n : ℕ) :=
  volume (project (v * tiny.unit⁻¹^n) '' tiny.attractor)

theorem fixed_direction (v : Circle) :
    let s := Real.log 169 / Real.log 125 - 1
    let ν := tiny.natural.map (project v)
    (∀ n, ∫⁻ y, normalized v y univ n = tail v n) ∧
    (∀ᵐ y ∂volume, hausdorffMeasure s (fibre v y) = 0 ∧
      ∀ U : Set ℂ, liminf (normalized v y U) atTop = 0 ∧
        limsup (normalized v y U) atTop ≤ 50 * ν.rnDeriv volume y ∧
        50 * ν.rnDeriv volume y < ∞) ∧
    (ν ⟂ₘ volume → ∀ᵐ y ∂volume, ∀ U : Set ℂ, Tendsto (normalized v y U) atTop (𝓝 0)) :=
  ⟨GPCountBudget.first_moment v,GPMultiplicity.all_directions v,GPMultiplicity.singular⟩

theorem return_scales {v : Circle} (ac : tiny.natural.map (project v) ≪ volume)
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {L : ℝ≥0∞}
    (ht : Tendsto (tail v ∘ i) atTop (𝓝 L)) {A : Set ℝ} (ma : MeasurableSet A) :
    Tendsto (fun j => ∫⁻ y in A, normalized v y univ (i j)) atTop
      (𝓝 (L * tiny.natural.map (project v) A)) :=
  GPCountWeak.on_sets ac hi ht ma

theorem typical_slices :
    let s := Real.log 169 / Real.log 125 - 1
    ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      let N := project v '' tiny.attractor
      let f := (tiny.natural.map (project v)).rnDeriv volume
      let κ := condDistrib id (project v) tiny.natural
      let L := limsup (tail v) atTop
      0 < volume N ∧ volume N ≤ L ∧ L ≤ 25 ∧
      ∀ᵐ y ∂volume.restrict N,
        (FibreMeasure.exactLocal (κ y) s ∧ dimH (fibre v y) = ENNReal.ofReal s) ∧
        (κ y).support = fibre v y ∧ hausdorffMeasure s (fibre v y) = 0 ∧
        ∀ U : Set ℂ, IsOpen U → (fibre v y ∩ U).Nonempty →
          dimH (fibre v y ∩ U) = ENNReal.ofReal s ∧
          Tendsto (fun n : ℕ => Real.log (hits v y U n) / n) atTop
            (𝓝 (Real.log (169/125))) ∧
          liminf (normalized v y U) atTop = 0 ∧
          0 < L * f y * κ y U ∧ L * f y * κ y U ≤ limsup (normalized v y U) atTop ∧
          limsup (normalized v y U) atTop ≤ 50 * f y ∧ 50 * f y < ∞ :=
  GPMultiplicity.typical

#print axioms fixed_direction
#print axioms return_scales
#print axioms typical_slices

end ConditionalPowers.GPBranchCountStatement
