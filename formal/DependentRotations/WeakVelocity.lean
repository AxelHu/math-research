import DependentRotations.WeakFixedPair

/-!
# Vanishing displacements and prescribed scaled velocities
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

def Small (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (a : ℕ → K) : Prop :=
  Tendsto (fun i => rotationOp ρ (a i)) atTop (𝓝 1)

def Velocity (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (s : ℕ → ℝ) (a : ℕ → K) (X : Op) : Prop :=
  Tendsto (fun i => (s i)⁻¹ • displacement ρ (a i)) atTop (𝓝 X)

theorem Small.norm (h : Small ρ a) :
    Tendsto (fun i => ‖displacement ρ (a i)‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp h

theorem Small.mul (ha : Small ρ a) (hb : Small ρ b) : Small ρ (fun i => a i*b i) := by
  unfold Small at *
  simpa only [rotationOp_mul,mul_one] using ha.mul hb

theorem Small.inv (ha : Small ρ a) : Small ρ (fun i => (a i)⁻¹) := by
  apply rotation_tendsto_one
  simpa only [displacement_inverse_norm] using ha.norm

theorem Velocity.norm (h : Velocity ρ s a X) (hp : ∀ i, 0 < s i) :
    Tendsto (fun i => ‖displacement ρ (a i)‖ / s i) atTop (𝓝 ‖X‖) := by
  unfold Velocity at h
  simpa only [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp _)).le,div_eq_inv_mul] using h.norm

theorem Velocity.small (h : Velocity ρ s a X) (hp : ∀ i, 0 < s i)
    (ht : Tendsto s atTop (𝓝 0)) : Small ρ a := by
  apply rotation_tendsto_one
  simpa only [div_mul_cancel₀ _ (hp _).ne',mul_zero] using (h.norm hp).mul ht

theorem Velocity.subseq (h : Velocity ρ s a X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Velocity ρ (s ∘ φ) (a ∘ φ) X :=
  (show Tendsto _ _ _ from h).comp hφ.tendsto_atTop

end DependentRotations.Mixing.Two
