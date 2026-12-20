import DependentRotations.WeakShort
import DependentRotations.StationaryRotations

/-!
# Stationary comparison from a local commutator decomposition

Approximation and block length are both derived here.
All structural instances are local to this file.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

attribute [local instance] closedDerived_normal closedDerived_compact
  compactHaar_probability compactHaar_invariant

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [DecidableEq α] (ρ : K →* (E ≃ₗᵢ[ℝ] E))
  {v : α → K} {p : List α → ℝ} {C D η : ℝ} {q : ℕ}

local notation "H" => closedDerived K
local notation "μ" => compactHaar H

theorem local_compare_rotations (hc : ∀ y, Continuous fun g : K => ρ g y)
    (ho : IsOpen (connectedComponent (1 : K)))
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hl : LocalBrackets H (rotationDist ρ) q D η) (hD : 0 ≤ D) (hη : 0 < η)
    (hs : StationaryWords p) (h : WordSource p C) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, ∀ A P : ℝ, 0 ≤ A → 0 ≤ P →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ F : (α → ℤ) → K → ℝ, (∀ z x, ‖F z x‖ ≤ 1) →
        (∀ z (x : K) (g h : H), ‖F z (x*g.val) - F z (x*h.val)‖ ≤ rotationDist ρ g h * (m:ℝ)^P) →
        |∑ w, cutLaw p b k m w *
          (F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹ -
            ∫ g : H, F (counts (List.ofFn w)) ((wordValue v (List.ofFn w))⁻¹ * g.val) ∂μ)|
              ≤ (m:ℝ)^(-A) := by
  obtain ⟨J,hJ,hAbe⟩ := closedDerived_abelian_of_open ho
  obtain ⟨r,hr,hn⟩ := rotation_short_nets_of_open ρ ho hv hc hl hD hη
  refine ⟨r,hr,?_⟩
  intro b hb A P hA hP
  exact stationary_compare_rotations ρ H μ (fun y => (hc y).comp continuous_subtype_val)
    J hs h (hr.trans_le hb) (hn b hb) hA hP

theorem local_rare_rotations (hc : ∀ y, Continuous fun g : K => ρ g y)
    (ho : IsOpen (connectedComponent (1 : K)))
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hl : LocalBrackets H (rotationDist ρ) q D η) (hD : 0 ≤ D) (hη : 0 < η)
    (hs : StationaryWords p) (h : WordSource p C) :
    ∀ A P : ℝ, 0 ≤ A → 0 ≤ P →
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ᶠ m : ℕ in atTop, ∀ (β : ℝ) (F : (α → ℤ) → K → ℝ),
      (∀ z x, 0 ≤ F z x) → (∀ z x, F z x ≤ 1) →
      (∀ z (x : K) (g h : H), ‖F z (x*g.val) - F z (x*h.val)‖ ≤ rotationDist ρ g h * (m:ℝ)^P) →
      (∀ z x, ∫ g : H, F z (x*g.val) ∂μ ≤ β) →
      ∑ w, marginal p m w * F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹
        ≤ C' * (β + (m:ℝ)^(-A)) := by
  obtain ⟨J,hJ,hAbe⟩ := closedDerived_abelian_of_open ho
  obtain ⟨r,hr,hn⟩ := rotation_short_nets_of_open ρ ho hv hc hl hD hη
  intro A P hA hP
  exact stationary_rare_rotations ρ H μ (fun y => (hc y).comp continuous_subtype_val)
    J hs h hr (hn r le_rfl) hA hP

end DependentRotations.Mixing
