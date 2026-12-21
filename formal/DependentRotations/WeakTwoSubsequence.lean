import DependentRotations.WeakTwoBarrier

/-!
# A nonzero residual supplies its own normalized limiting direction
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

theorem residual_scale (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (x y : K) :
    ‖displacement ρ (x*y⁻¹)‖ = rotationDist ρ y x := by
  rw [displacement_norm,← rotation_right ρ y (x*y⁻¹) 1,inv_mul_cancel_right,one_mul]
  exact (rotation_bracket_distance ρ).symm x y

theorem Small.subseq (h : Small ρ a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Small ρ (a ∘ φ) := (show Tendsto _ _ _ from h).comp hφ.tendsto_atTop

variable [FiniteDimensional ℝ E]

theorem extract_direction {z : ℕ → H} {r : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hb : ∀ i, r i ≤ (s i)^2)
    (hd : ∀ i, ‖displacement ρ (z i).val‖ = r i) :
    ∃ X ∈ tangentUnits ρ H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Velocity ρ (r ∘ φ) (fun i => (z (φ i)).val) X := by
  have ht : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (hr i).le) hb
    simpa using hs.pow 2
  have hp (i : ℕ) : 0 < ‖displacement ρ (z i).val‖ := (hr i).trans_eq (hd i).symm
  obtain ⟨X,hx,φ,hφ,hv⟩ := subseq_limitDirection (f := fun x : H => displacement ρ x.val)
    z hp (by simpa only [hd] using ht)
  refine ⟨X,hx,φ,hφ,?_⟩
  simpa only [Velocity,unitDirection,Function.comp_apply,hd] using hv

theorem residual_vanish {r : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hp : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
    (hb : ∀ i, r i ≤ (s i)^2) :
    Tendsto (fun i => r i / s i) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => (div_pos (hr i) (hp i)).le) _ hs
  intro i
  rw [div_le_iff₀ (hp i),← pow_two]
  exact hb i

end DependentRotations.Mixing.Two
