import DependentRotations.WeakRare
import DependentRotations.PowerDrop

/-! Rotation estimates for stationary cylinder probabilities. -/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter WeakFourth

variable {K α E : Type*} [DecidableEq α] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))
  (H : Subgroup K) [H.Normal] [CompactSpace H] [MeasurableMul H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable [Fintype α] [FiniteDimensional ℝ E]
  {v : α → K} {p : List α → ℝ} {C A P : ℝ} {b : ℕ}

theorem stationary_compare_rotations (hc : ∀ y, Continuous fun g : H => ρ g.val y)
    (J : Subgroup (K ⧸ H)) [J.FiniteIndex] [IsMulCommutative J]
    (hs : StationaryWords p) (h : WordSource p C) (hb : 0 < b)
    (hn : EqualCountNets H.subtype (fun g h : H => rotationDist ρ g h) v b)
    (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ F : (α → ℤ) → K → ℝ, (∀ z x, ‖F z x‖ ≤ 1) →
        (∀ z (x : K) (g h : H), ‖F z (x*g.val) - F z (x*h.val)‖ ≤ rotationDist ρ g h * (m:ℝ)^P) →
        |∑ w, cutLaw p b k m w *
          (F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹ -
            ∫ g : H, F (counts (List.ofFn w)) ((wordValue v (List.ofFn w))⁻¹ * g.val) ∂μ)|
              ≤ (m:ℝ)^(-A) := by
  exact compare_rotations ρ H μ hc J h hs.pos hb (exponent_pos (angle_range h.one_le).2)
    (by norm_num : (0 : ℝ) ≤ 49152)
    (hs.power_drop h (rotationWords_outside ρ H μ v) b) hn hA hP

theorem stationary_rare_rotations (hc : ∀ y, Continuous fun g : H => ρ g.val y)
    (J : Subgroup (K ⧸ H)) [J.FiniteIndex] [IsMulCommutative J]
    (hs : StationaryWords p) (h : WordSource p C) (hb : 0 < b)
    (hn : EqualCountNets H.subtype (fun g h : H => rotationDist ρ g h) v b)
    (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ᶠ m : ℕ in atTop, ∀ (β : ℝ) (F : (α → ℤ) → K → ℝ),
      (∀ z x, 0 ≤ F z x) → (∀ z x, F z x ≤ 1) →
      (∀ z (x : K) (g h : H), ‖F z (x*g.val) - F z (x*h.val)‖ ≤ rotationDist ρ g h * (m:ℝ)^P) →
      (∀ z x, ∫ g : H, F z (x*g.val) ∂μ ≤ β) →
      ∑ w, marginal p m w * F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹
        ≤ C' * (β + (m:ℝ)^(-A)) := by
  exact rare_rotations ρ H μ hc J h hs.pos hb (exponent_pos (angle_range h.one_le).2)
    (by norm_num : (0 : ℝ) ≤ 49152)
    (hs.power_drop h (rotationWords_outside ρ H μ v) b) hn hA hP

end DependentRotations.Mixing
