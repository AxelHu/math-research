import KleinCorrelations.State

/-!
# Exact weighted comparison

The comparison holds against every commuting strategy on every real
inner product space, with no finite-dimensional hypothesis on that
competitor. The minimizer on the equatorial side is explicitly
realized by the complex bitstring model.
-/

noncomputable section

namespace KleinCorrelations

universe u
variable {X J Q : Type*} [Fintype X] [DecidableEq X]
  [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq Q]

/-- The equatorial strategy attains a prescribed angular minimum and
no strategy of commuting local involutions can improve on it. -/
def Optimal (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (v : ℝ) : Prop :=
  IsLeast (Set.range (phaseLoss L b μ)) v ∧
  (∃ θ, gameLoss L b μ (GHZ.strategy θ) = v) ∧
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Strategy J Q E), v ≤ gameLoss L b μ S

/-- The arbitrary-weight formula, including laws with zero atoms. -/
theorem exact_value (L : J → X → Q) (b r : X → ℤ) (μ : X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (line : KernelLine L r)
    (w : List X) (word : ExactWord L r w) (odd : Odd (∑ x, r x * b x)) :
    ∃ v : ℝ, IsLeast (cost μ '' admissible (fun x => (r x).natAbs)) v ∧
      Optimal.{u} L b μ v := by
  obtain ⟨d, hd, hm, θ, hθ⟩ := phase_minimum L b r μ line odd
  refine ⟨cost μ d, ⟨⟨d, hd, rfl⟩, ?_⟩, ⟨⟨θ, hθ⟩, ?_⟩,
    ⟨θ, (GHZ.loss_eq L b μ θ).trans hθ⟩, ?_⟩
  · rintro y ⟨e, he, rfl⟩
    exact hm he
  · rintro y ⟨φ, rfl⟩
    obtain ⟨e, he, hle⟩ := exact_lower L b r μ hμ (GHZ.strategy φ) w word odd
    rw [GHZ.loss_eq] at hle
    exact (hm he).trans hle
  · intro E _ _ S
    obtain ⟨e, he, hle⟩ := exact_lower L b r μ hμ S w word odd
    exact (hm he).trans hle

end KleinCorrelations
