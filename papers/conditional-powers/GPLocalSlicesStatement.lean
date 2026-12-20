import ConditionalPowers.GPLocalSlices

/-! Simultaneous geometric and conditional conclusions at almost every
Lebesgue value in the whole projected set, including overlaps. -/

noncomputable section
namespace ConditionalPowers.GPLocalSlicesStatement

open Set MeasureTheory ProbabilityTheory GaussianPins
open scoped ENNReal
open FibreMeasure

theorem images :
    let μ := tiny.natural
    let d := Real.log 169 / Real.log 125
    ∀ᵐ θ : ℝ,
      let π := project (Circle.exp θ)
      let N := π '' tiny.attractor
      let ν := μ.map π
      0 < volume N ∧ ν ≪ volume.restrict N ∧ volume.restrict N ≪ ν ∧
      ∀ᵐ y ∂volume.restrict N,
        let K := tiny.attractor ∩ π ⁻¹' {y}
        exactLocal (condDistrib id π μ y) (d-1) ∧
        (condDistrib id π μ y).support = K ∧
        dimH K = ENNReal.ofReal (d-1) ∧
        ∀ U : Set ℂ, IsOpen U → (K ∩ U).Nonempty →
          dimH (K ∩ U) = ENNReal.ofReal (d-1) := by
  intro μ d
  filter_upwards [GPLocalSlices.almost_everywhere] with θ h
  refine ⟨h.2.2.1,h.1,h.2.1,?_⟩
  filter_upwards [h.2.2.2] with y hy
  exact ⟨hy.1.1,hy.2.2.1,hy.1.2,hy.2.2.2⟩

#print axioms images

end ConditionalPowers.GPLocalSlicesStatement
