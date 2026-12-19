import ConditionalPowers.GPSharpness

/-! The explicit 169-map source, all line projections, and the sharp
orthogonal and mixed-star endpoints. -/

noncomputable section
namespace ConditionalPowers.GPAllDirectionsStatement

open Set MeasureTheory
open scoped ENNReal
open GaussianPins OriginalSharpGP OriginalSharpModel OriginalMixedStarEdges
  SharpExactExamples FibreMeasure

/-- Each line projection has local dimension one almost everywhere for
its own projected measure. The directions with a null image and singular
law include the indicated dense Gδ. -/
theorem planar :
    let μ := tiny.natural
    let d := Real.log 169 / Real.log 125
    let D := recurrent tiny.unit tiny.N
    1 < d ∧ exactLocal μ d ∧
    (∀ v : Circle,
      let K := project v '' tiny.attractor
      let ν := μ.map (project v)
      IsCompact K ∧ (∀ᵐ y ∂ν, y ∈ K) ∧ exactLocal ν 1 ∧ dimH K = 1) ∧
    Dense D ∧ IsGδ D ∧
    (∀ v ∈ D, volume (project v '' tiny.attractor) = 0 ∧
      μ.map (project v) ⟂ₘ volume) := by
  intro μ d D
  obtain ⟨hd,he⟩ := OriginalGPDarkLaw.source
  obtain ⟨dense,g⟩ := GPSharpness.residual
  refine ⟨hd,he,?_,dense,g,fun _ h => ⟨GPSharpness.zero h,GPSharpness.singular h⟩⟩
  intro v
  obtain ⟨cp,car⟩ := SharpLocalClock.carried v
  exact ⟨cp,car,GPAllDirections.line v,GPSharpness.dim v⟩

/-- The complete zero-volume, non-absolutely-continuous and mutually
singular loci coincide for the same example at every parameter. -/
theorem projection {m k : ℕ} {t : ℝ} (hk : 0 < k) (kt : (k : ℝ) < t) (tm : t ≤ m) :
    ExactSharp m k t :=
  GPSharpness.projection hk kt tm

/-- Each recurrent direction simultaneously works at every arm count
and every choice of mixed edges and pins. -/
theorem star (v : Circle) (h : v ∈ recurrent tiny.unit tiny.N) (a : ℕ) :
    let K := OriginalSharpStar.set a (N v)
    let ρ := OriginalSharpStar.m a (sigma v)
    IsCompact K ∧ (∀ᵐ x ∂ρ, x ∈ K) ∧ exactLocal ρ (a+1 : ℕ) ∧
    dimH K = ((a+1 : ℕ) : ℝ≥0∞) ∧ volume K = 0 ∧ SharpStarSingular.Failure K ρ ∧
    ∀ (edge : Fin (a+1) → Edge (E (a+1))) (p : Fin (a+1) → E (a+1)),
      let f := actual edge p ∘ (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
      volume (f '' K) = 0 ∧ ρ.map f ⟂ₘ volume ∧ ¬ ρ.map f ≪ volume :=
  SharpStarSingular.endpoint v (GPSharpness.direction h) a

#print axioms ConditionalPowers.GPAllDirections.line
#print axioms planar
#print axioms projection
#print axioms star
end ConditionalPowers.GPAllDirectionsStatement
