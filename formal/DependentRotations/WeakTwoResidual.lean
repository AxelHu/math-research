import DependentRotations.WeakTwoIncrement

/-!
# Comparison of residuals at their own scale
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {a b c g : ℕ → K} {s t : ℕ → ℝ}

theorem same_velocity (ha : Velocity ρ s a X) (hb : Velocity ρ s b X)
    (hs : ∀ i, 0 < s i) :
    Tendsto (fun i => rotationDist ρ (a i) (b i) / s i) atTop (𝓝 0) := by
  unfold Velocity at ha hb
  have h := (ha.sub hb).norm
  simpa only [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hs _)).le,
    displacement_sub,sub_self,norm_zero,div_eq_inv_mul] using h

theorem correction {u v p q : ℕ → K} {A B U V : Op} {r : ℕ → ℝ}
    (ha : Small ρ a) (hb : Small ρ b) (hu : Small ρ u) (hv : Small ρ v)
    (hp : Small ρ p) (hq : Small ρ q)
    (hA : Velocity ρ s a A) (hB : Velocity ρ s b B)
    (hU : Velocity ρ t p U) (hV : Velocity ρ t q V)
    (hr : ∀ i, 0 < r i) (he : ∀ i, s i * t i = r i)
    (hg : Velocity ρ r (fun i => g i * (moves (a i) (b i) (u i) (v i))⁻¹)
      (adj A U + adj B V)) :
    Tendsto (fun i => rotationDist ρ (moves (a i) (b i) (u i*p i) (v i*q i)) (g i) / r i)
      atTop (𝓝 0) := by
  have hh := increment ha hb hu hv hp hq hA hB hU hV
  simp only [he] at hh
  simpa only [rotation_right] using same_velocity hh hg hr

end DependentRotations.Mixing.Two
