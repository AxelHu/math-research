import DependentRotations.WeakCountComparison
import DependentRotations.WeakMatrixChart

/-!
# Uniform comparison on a finite-dimensional orthogonal group

The distance is the actual operator norm. The only regularity of the
representation used is continuity of each orbit restricted to the kernel.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

variable {K α E : Type*} [DecidableEq α] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))
  (H : Subgroup K) [H.Normal] [CompactSpace H] [MeasurableMul H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

/-- The word representation attached to the rotation and the count. -/
def rotationWords (v : α → K) :=
  ((kernelData H μ (rotationDist ρ) (rotation_left ρ) (rotation_right ρ)).marked
    (Counts α)).words (markedLetter v)

theorem rotationWords_outside (v : α → K) : OutsideFirst (rotationWords ρ H μ v) :=
  ((kernelData H μ (rotationDist ρ) (rotation_left ρ) (rotation_right ρ)).marked
    (Counts α)).outside (markedLetter v)

variable [Fintype α] [FiniteDimensional ℝ E]
  {v : α → K} {p : List α → ℝ} {C A P γ D : ℝ} {b : ℕ}

theorem compare_rotations (hc : ∀ y, Continuous fun g : H => ρ g.val y)
    (J : Subgroup (K ⧸ H)) [J.FiniteIndex] [IsMulCommutative J]
    (h : WordSource p C) (hf : ∀ w, 0 < p w) (hb : 0 < b)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y,
      sourceCost (rotationWords ρ H μ v) p b N y ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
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
  let e := stdOrthonormalBasis ℝ E
  have hs : Continuous fun g : H => rotationDist ρ 1 g :=
    (continuous_const.sub (continuous_rotationOp ρ e (θ := H.subtype) hc)).norm
  have hz : rotationDist ρ 1 1 = 0 := by rw [rotationDist, sub_self, norm_zero]
  exact compare_counts H μ (rotationDist ρ) (rotation_left ρ) (rotation_right ρ)
    hs hz (fun _ => norm_nonneg _) (matrixChart ρ e H.subtype)
    J h hf hb hγ hD hdrop hn hA hP

end DependentRotations.Mixing
