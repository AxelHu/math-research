import KleinCorrelations.Residual

/-!
# The commuting and equatorial minima on an odd incidence line

The strategy space here ranges over complex inner product spaces.
For the set of attainable losses we use the universe of the player
type, which contains the explicit bitstring witness. The universal
lower bound also holds separately in every universe.
-/

noncomputable section

open Real

namespace KleinCorrelations

universe u v

variable {X Q : Type*} {J : Type u} [Fintype X] [Fintype J]

/-- Attainable losses in the commuting projective observable model. -/
def commutingLosses (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) : Set ℝ :=
  {a | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
         (S : ComplexStrategy J Q E), complexLoss L b μ S = a}

variable [DecidableEq J] [Nonempty J]

/-- A common least loss, with explicit attainment by the GHZ strategy. -/
def CommonMinimum (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (a : ℝ) : Prop :=
  IsLeast (commutingLosses L b μ) a ∧ IsLeast (Set.range (phaseLoss L b μ)) a ∧
  ∃ θ, complexLoss L b μ (GHZ.complexStrategy θ) = a

lemma Optimal.common {L : J → X → Q} {b : X → ℤ} {μ : X → ℝ} {a : ℝ}
    (h : Optimal.{u} L b μ a) : CommonMinimum L b μ a := by
  obtain ⟨⟨θ, he⟩, hle⟩ := h.complex
  refine ⟨⟨⟨GHZ.Space J, inferInstance, inferInstance, GHZ.complexStrategy θ, he⟩, ?_⟩,
    h.1, θ, he⟩
  rintro _ ⟨E, nE, iE, S, rfl⟩
  exact hle E S

variable [DecidableEq X] [DecidableEq Q]

/-- The complex comparison in terms of the integer kernel alone. -/
theorem weighted_value (L : J → X → Q) (b r : X → ℤ) (μ : X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (line : IntegralLine L r)
    (w : List X) (word : ExactWord L r w) (odd : Odd (∑ x, r x * b x)) :
    ∃ a : ℝ, IsLeast (cost μ '' admissible (fun x => (r x).natAbs)) a ∧
      CommonMinimum L b μ a := by
  obtain ⟨a, ha, h⟩ := exact_value.{u} L b r μ hμ line.toKernelLine w word odd
  exact ⟨a, ha, h.common⟩

theorem length_value (L : J → X → Q) (b r : X → ℤ) (line : IntegralLine L r)
    (w : List X) (word : ExactWord L r w) (odd : Odd (∑ x, r x * b x)) :
    CommonMinimum L b (law (fun x => (r x).natAbs))
      (sin (π / (2 * (total (fun x => (r x).natAbs) : ℝ))) ^ 2) :=
  (proportional_value.{u} L b r line.toKernelLine w word odd).common

end KleinCorrelations
