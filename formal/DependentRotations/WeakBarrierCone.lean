import DependentRotations.WeakAlgebraicGroup

/-!
# Uniform exclusion of positive residuals on a cone of first entries
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}

theorem small_of_cost {u : ℕ → H} {l : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 0))
    (hu : ∀ i, rotationDist ρ (u i).val 1 ≤ l i) : Small ρ (fun i => (u i).val) := by
  apply rotation_tendsto_one
  simp only [displacement_norm]
  exact squeeze_zero (fun i => (rotation_bracket_distance ρ).nonneg _ _) hu hl

variable [FiniteDimensional ℝ E]

/-- Uniform in the first entries, the base point and the scale of the residual. -/
theorem barrier_radius {A B : Op} (hf : FixedPair (bracketPlane ρ H) A B)
    (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ l : ℝ, 0 < l ∧ ∀ (s : ℝ) (a b u v g : H), 0 < s → s ≤ l →
      ‖s⁻¹ • displacement ρ a.val - A‖ ≤ l →
      ‖s⁻¹ • displacement ρ b.val - B‖ ≤ l →
      rotationDist ρ u.val 1 + rotationDist ρ v.val 1 ≤ l →
      rotationDist ρ (moves a b u v).val g.val ≤ l*s →
      Barrier H (rotationDist ρ) a.val b.val u.val v.val g.val (l*s) →
      rotationDist ρ (moves a b u v).val g.val = 0 := by
  by_contra! h
  obtain ⟨l,_,hl,hl'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose s a b u v g hp hs ha hb hu he hm hn using fun i => h (l i) (hl i)
  have hs' : Tendsto s atTop (𝓝 0) := squeeze_zero (fun i => (hp i).le) hs hl'
  have hA : Velocity ρ s (fun i => (a i).val) A :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ha hl')
  have hB : Velocity ρ s (fun i => (b i).val) B :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb hl')
  have hd := rotation_bracket_distance ρ
  have hu' : Small ρ (fun i => (u i).val) :=
    small_of_cost hl' (fun i => (le_add_of_nonneg_right (hd.nonneg (v i).val 1)).trans (hu i))
  have hv' : Small ρ (fun i => (v i).val) :=
    small_of_cost hl' (fun i => (le_add_of_nonneg_left (hd.nonneg (u i).val 1)).trans (hu i))
  let r i := rotationDist ρ (moves (a i) (b i) (u i) (v i)).val (g i).val
  let z i := g i * (moves (a i) (b i) (u i) (v i))⁻¹
  have hr (i : ℕ) : 0 < r i := lt_of_le_of_ne (hd.nonneg _ _) (Ne.symm (hn i))
  have hr' (i : ℕ) : r i ≤ (l i)^2 := by
    rw [pow_two]
    exact (he i).trans (mul_le_mul_of_nonneg_left (hs i) (hl i).le)
  have hz (i : ℕ) : ‖displacement ρ (z i).val‖ = r i :=
    residual_scale ρ (g i).val (moves (a i) (b i) (u i) (v i)).val
  obtain ⟨X,hx,φ,hφ,hX⟩ := extract_direction hl' hr hr' hz
  have ht' : Tendsto (fun i => r i / s i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (div_pos (hr i) (hp i)).le)
      (fun i => (div_le_iff₀ (hp i)).mpr (he i)) hl'
  exact no_barrier (g := fun i => (g (φ i)).val) hf (ht hx)
    ((hA.small hp hs').subseq hφ) ((hB.small hp hs').subseq hφ)
    (hu'.subseq hφ) (hv'.subseq hφ) (hA.subseq hφ) (hB.subseq hφ)
    (ht'.comp hφ.tendsto_atTop) (fun i => div_pos (hr (φ i)) (hp (φ i)))
    (hl'.comp hφ.tendsto_atTop) (fun i => hl (φ i)) (fun i => hp (φ i))
    (r := r ∘ φ) (fun i => hr (φ i)) (fun i => mul_div_cancel₀ _ (hp (φ i)).ne')
    hX (fun _ => rfl) (fun i => hm (φ i))

end DependentRotations.Mixing.Two
