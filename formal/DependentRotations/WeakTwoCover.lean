import DependentRotations.WeakTwoFailure

/-!
# Uniform two-commutator image inclusion at every sufficiently small scale
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H] [FiniteDimensional ℝ E]

theorem cover {A B : Op} (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : FixedPair (bracketPlane ρ H) A B) (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η → Covers H (rotationDist ρ) C s := by
  by_contra! h
  obtain ⟨l,_,hl,hl'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let C (i : ℕ) := ‖A‖ + ‖B‖ + (l i)⁻¹
  have hC (i : ℕ) : 0 < C i := by
    have := hl i
    unfold C
    positivity
  choose s hs hb hn using fun i => h (C i) ((l i)^2) (hC i) (sq_pos_of_pos (hl i))
  have hs' : Tendsto s atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (hs i).le) hb
    simpa using hl'.pow 2
  obtain ⟨a,ha,hA⟩ := realize hf.1 hs hs'
  obtain ⟨b,hb',hB⟩ := realize hf.2.1 hs hs'
  let d := rotationDist ρ
  have hd := rotation_bracket_distance ρ
  have hα (i : ℕ) : (l i)⁻¹ ≤ C i := le_add_of_nonneg_left (by positivity)
  have hβ (i : ℕ) : d (a i).val 1 + d (b i).val 1 ≤ C i*s i := by
    unfold d C
    rw [← displacement_norm,← displacement_norm]
    have hp := (inv_pos.mpr (hl i)).le
    nlinarith [ha i,hb' i,mul_nonneg hp (hs i).le]
  have ho := continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have hdc (y : K) : Continuous fun x => d x y := (ho.sub continuous_const).norm
  choose g u v hr he hu hm using fun i =>
    failure hd hdc (hl i) (hs i) (hb i) (hα i) (hn i) (a := a i) (b := b i) (hβ i)
  have h₁ : Small ρ (fun i => (u i).val) := by
    apply rotation_tendsto_one
    simp only [displacement_norm]
    exact squeeze_zero (fun _ => hd.nonneg _ _) (fun i =>
      (le_add_of_nonneg_right (hd.nonneg _ _)).trans (hu i)) hl'
  have h₂ : Small ρ (fun i => (v i).val) := by
    apply rotation_tendsto_one
    simp only [displacement_norm]
    exact squeeze_zero (fun _ => hd.nonneg _ _) (fun i =>
      (le_add_of_nonneg_left (hd.nonneg _ _)).trans (hu i)) hl'
  exact no_remainders hf ht hA hB h₁ h₂ hs' hs hl' hl hr he hm

end DependentRotations.Mixing.Two
