import ConditionalPowers.GPExceptionalDirections

/-! Direct statements for the explicit uniform 169-map system. -/

noncomputable section
namespace ConditionalPowers.GPExceptionalDirectionsStatement
open GaussianPins MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open FibreMeasure GPExceptionalDirections

/-- All finite-dimensional real linear observations, including rank zero. -/
theorem observations {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (L : ℂ →L[ℝ] Y) :
    exactLocal (tiny.natural.map L)
      (min (Module.finrank ℝ L.range : ℝ) (Real.log 169 / Real.log 125)) :=
  GPLinearObservation.projected L

/-- The two actual exceptional loci. No identification of the two
sets is needed. The statement also distinguishes the explicitly
recurrent subset. -/
theorem loci :
    let μ := tiny.natural
    let T := {v : Circle | volume (project v '' tiny.attractor) = 0}
    let S := {v : Circle | μ.map (project v) ⟂ₘ volume}
    recurrent tiny.unit tiny.N ⊆ T ∧ T ⊆ S ∧
    S = {v | ¬ μ.map (project v) ≪ volume} ∧
    (Dense T ∧ IsGδ T ∧ dimH T = 0) ∧
    (Dense S ∧ IsGδ S ∧ dimH S = 0) ∧
    (∀ v ∈ T, essSup (fun y => dimH (tiny.attractor ∩ project v ⁻¹' {y})) volume = 0) := by
  intro μ T S
  exact ⟨GPExceptionalTopology.recurrence,GPExceptionalTopology.inclusion,
    Set.ext GPExceptionalTopology.dichotomy,zero_length,singular_law,
    fun _ h => null_slices h⟩

/-- Positive length and exact fibres off a zero-dimensional set. The
two almost-everywhere quantifiers use different stated measures. -/
theorem slicing :
    let μ := tiny.natural
    let d := Real.log 169 / Real.log 125
    let f := fun v : Circle => fun y => dimH (tiny.attractor ∩ project v ⁻¹' {y})
    let hit := fun v : Circle => fun y =>
      exactLocal (condDistrib id (project v) μ y) (d-1) ∧ f v y = ENNReal.ofReal (d-1)
    let ok := fun v : Circle =>
      μ.map (project v) ≪ volume ∧ 0 < volume (project v '' tiny.attractor) ∧
      essSup (f v) volume = ENNReal.ofReal (d-1) ∧
      (∀ᵐ y ∂μ.map (project v), hit v y) ∧ 0 < volume {y | hit v y}
    (∀ v, ∀ᵐ y ∂volume, f v y ≤ ENNReal.ofReal (d-1)) ∧
    dimH {v | ¬ ok v} = 0 ∧
    dimH {θ : ℝ | ¬ ok (Circle.exp θ)} = 0 ∧
    (∀ᵐ θ : ℝ, ok (Circle.exp θ)) := by
  intro μ d f hit ok
  exact ⟨upper,bound,angular⟩

#print axioms ConditionalPowers.GPProductPlanes.operators
#print axioms observations
#print axioms loci
#print axioms slicing
end ConditionalPowers.GPExceptionalDirectionsStatement
