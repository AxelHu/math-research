import DependentRotations.WeakLocalMap

/-!
# Selection of one pair for all base points at a given scale
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  [FiniteDimensional ℝ E]
local notation "d" => rotationDist ρ

theorem choose_first {A B : Op} (hf : FixedPair (bracketPlane ρ H) A B)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r → ∃ a b : H,
      d a.val 1 + d b.val 1 ≤ (‖A‖ + ‖B‖) * s ∧
      ‖s⁻¹ • displacement ρ a.val - A‖ ≤ η ∧
      ‖s⁻¹ • displacement ρ b.val - B‖ ≤ η := by
  by_contra! hn
  obtain ⟨l, _, hl, hl'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose s hs hb hh using fun i => hn (l i) (hl i)
  have hs' : Tendsto s atTop (𝓝 0) := squeeze_zero (fun i => (hs i).le) hb hl'
  obtain ⟨a, ha, hA⟩ := realize hf.1 hs hs'
  obtain ⟨b, hb', hB⟩ := realize hf.2.1 hs hs'
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp hA).eventually (gt_mem_nhds hη)
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp hB).eventually (gt_mem_nhds hη)
  obtain ⟨i, hi, hj⟩ := (h₁.and h₂).exists
  have hu : d (a i).val 1 + d (b i).val 1 ≤ (‖A‖ + ‖B‖) * s i := by
    rw [← displacement_norm, ← displacement_norm, mul_comm, mul_add]
    exact add_le_add (ha i) (hb' i)
  exact (hh i (a i) (b i) hu hi.le).not_ge hj.le

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
local notation "G" => closedDerived K

theorem uniform_lifts (ρ : K →* (E ≃ₗᵢ[ℝ] E))
    (hc : ∀ y, Continuous fun g : K => ρ g y) (hi : Set.InjOn ρ (G : Set K)) :
    ∃ M C η : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η →
      ∃ a b : G, rotationDist ρ a.val 1 + rotationDist ρ b.val 1 ≤ M * s ∧
        LiftsAt (rotationDist ρ) a b s C η := by
  haveI : CompactSpace G := closedDerived_compact
  obtain ⟨A, B, h⟩ := (derived_plane ρ hc).represent
  rw [← closedDerived_plane_eq ρ hc] at h
  obtain ⟨C, η, hC, hη, ho⟩ := regular_pair hc hi h (closedDerived_spanned ρ hc)
  obtain ⟨r, hr, hh⟩ := choose_first h hη
  refine ⟨‖A‖ + ‖B‖, C, min r η, by positivity, hC, lt_min hr hη, ?_⟩
  intro s hs hb
  obtain ⟨a, b, hcost, ha, hb'⟩ := hh s hs (le_min_iff.mp hb).1
  have he := ho s a b hs (le_min_iff.mp hb).2 ha hb'
  refine ⟨a, b, hcost, ?_⟩
  intro p x hp hx
  exact he p x (hp.trans (min_le_right _ _))
    (hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le))

end DependentRotations.Mixing.Two
