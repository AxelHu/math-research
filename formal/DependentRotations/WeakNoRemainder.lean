import DependentRotations.WeakTwoSubsequence

/-!
# Excluding any sequence of positive penalized minima at vanishing scales
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

theorem no_remainders {a b u v g : ℕ → H} {A B : Op} {s l : ℕ → ℝ}
    (hf : FixedPair (bracketPlane ρ H) A B) (ht : tangentUnits ρ H ⊆ bracketPlane ρ H)
    (hA : Velocity ρ s (fun i => (a i).val) A)
    (hB : Velocity ρ s (fun i => (b i).val) B)
    (hu : Small ρ (fun i => (u i).val)) (hv : Small ρ (fun i => (v i).val))
    (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ i, 0 < s i)
    (hl : Tendsto l atTop (𝓝 0)) (hl' : ∀ i, 0 < l i)
    (hr : ∀ i, 0 < rotationDist ρ (moves (a i) (b i) (u i) (v i)).val (g i).val)
    (hb : ∀ i, rotationDist ρ (moves (a i) (b i) (u i) (v i)).val (g i).val ≤ (s i)^2)
    (hm : ∀ i, Barrier H (rotationDist ρ) (a i).val (b i).val
      (u i).val (v i).val (g i).val (l i * s i)) : False := by
  let r i := rotationDist ρ (moves (a i) (b i) (u i) (v i)).val (g i).val
  let z i := g i * (moves (a i) (b i) (u i) (v i))⁻¹
  have hd (i : ℕ) : ‖displacement ρ (z i).val‖ = r i :=
    residual_scale ρ (g i).val (moves (a i) (b i) (u i) (v i)).val
  obtain ⟨X,hx,φ,hφ,hX⟩ := extract_direction hs hr hb hd
  let t i := r i / s i
  have ht' : Tendsto t atTop (𝓝 0) := residual_vanish hs hp hr hb
  exact no_barrier (g := fun i => (g (φ i)).val) hf (ht hx)
    ((hA.small hp hs).subseq hφ) ((hB.small hp hs).subseq hφ)
    (hu.subseq hφ) (hv.subseq hφ) (hA.subseq hφ) (hB.subseq hφ)
    (ht'.comp hφ.tendsto_atTop) (fun i => div_pos (hr (φ i)) (hp (φ i)))
    (hl.comp hφ.tendsto_atTop) (fun i => hl' (φ i)) (fun i => hp (φ i))
    (r := r ∘ φ) (fun i => hr (φ i)) (fun i => mul_div_cancel₀ _ (hp (φ i)).ne')
    hX (fun _ => rfl) (fun i => hm (φ i))

end DependentRotations.Mixing.Two
