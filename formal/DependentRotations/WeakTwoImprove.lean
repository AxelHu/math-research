import DependentRotations.WeakTwoResidual

/-!
# Prescribed increments make the rescaled error tend to zero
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

variable [FiniteDimensional ℝ E]

theorem improve {u v : ℕ → K} {A B : Op} {r : ℕ → ℝ}
    (hf : FixedPair (bracketPlane ρ H) A B) (hx : X ∈ bracketPlane ρ H)
    (ha : Small ρ a) (hb : Small ρ b) (hu : Small ρ u) (hv : Small ρ v)
    (hA : Velocity ρ s a A) (hB : Velocity ρ s b B)
    (ht : Tendsto t atTop (𝓝 0)) (ht' : ∀ i, 0 < t i)
    (hr : ∀ i, 0 < r i) (he : ∀ i, s i * t i = r i)
    (hg : Velocity ρ r (fun i => g i * (moves (a i) (b i) (u i) (v i))⁻¹) X) :
    ∃ (p q : ℕ → H) (C : ℝ), (∀ i, rotationDist ρ (p i).val 1 + rotationDist ρ (q i).val 1
      ≤ t i * C) ∧ Tendsto (fun i =>
        rotationDist ρ (moves (a i) (b i) (u i*(p i).val) (v i*(q i).val)) (g i) / r i)
        atTop (𝓝 0) := by
  obtain ⟨U,hU,V,hV,he'⟩ := hf.2.2 _ hx
  obtain ⟨p,hp,hp'⟩ := realize hU ht' ht
  obtain ⟨q,hq,hq'⟩ := realize hV ht' ht
  refine ⟨p,q,‖U‖+‖V‖,?_,?_⟩
  · intro i
    rw [mul_add,← displacement_norm,← displacement_norm]
    exact add_le_add (hp i) (hq i)
  · rw [← he'] at hg
    exact correction ha hb hu hv (hp'.small ht' ht) (hq'.small ht' ht)
      hA hB hp' hq' hr he hg

end DependentRotations.Mixing.Two
