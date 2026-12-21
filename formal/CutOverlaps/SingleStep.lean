import CutOverlaps.SecantComposition

/-! Uniform estimates on one letter, using constants common to
all points. Increasing the distortion constant and moving the
contraction factor up toward one preserve the estimates. -/

noncomputable section
open Set
namespace CutOverlaps.Distortion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x y : 𝕜}
    {C D ρ σ : ℝ}

structure Step (f : 𝕜 → 𝕜) (x y : 𝕜) (C ρ : ℝ) : Prop where
  low : 1 ≤ C*‖dslope f x y‖
  high : ‖dslope f x y‖ ≤ ρ
  close : ‖dslope f x y-deriv f x‖ ≤ C*dist y x
  variation : ‖deriv f y-deriv f x‖ ≤ C*dist y x

theorem Step.mono (h : Step f x y C ρ) (le : C ≤ D) (up : ρ ≤ σ) :
    Step f x y D σ :=
  ⟨h.low.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),h.high.trans up,
    h.close.trans (mul_le_mul_of_nonneg_right le dist_nonneg),
    h.variation.trans (mul_le_mul_of_nonneg_right le dist_nonneg)⟩

theorem Step.contracts (h : Step f x y C ρ) : dist (f y) (f x) ≤ ρ*dist y x := by
  rw [←distance,mul_comm]
  exact mul_le_mul_of_nonneg_right h.high dist_nonneg

theorem Step.minimum (h : Step f x x C ρ) : 1 ≤ C*‖deriv f x‖ := by
  simpa using h.low

theorem Step.relative (h : Step f x y C ρ) (p : 0 ≤ C) (base : Step f x x C ρ)
    (other : Step f y y C ρ) :
    Pair (dslope f x y) (deriv f x) (C^2*dist y x) ∧
    Pair (deriv f y) (deriv f x) (C^2*dist y x) :=
  ⟨Pair.of_dist p dist_nonneg h.close h.low base.minimum,
    Pair.of_dist p dist_nonneg h.variation other.minimum base.minimum⟩

end CutOverlaps.Distortion
