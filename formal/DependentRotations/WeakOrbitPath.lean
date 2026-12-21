import DependentRotations.WeakLiftCompact

/-!
# One pair for every controlled tree in the closed derived group
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [FiniteDimensional ℝ E] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

local notation "d" => rotationDist ρ
local notation "G" => closedDerived K

universe u

/-- A single pair of first entries, fixed before choosing any index tree or data. -/
theorem uniform_tree (hc : ∀ y, Continuous fun g : K => ρ g y) (hi : Set.InjOn ρ (G : Set K)) :
    ∃ M C η : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η →
      ∃ a b : G, d a.val 1 + d b.val 1 ≤ M * s ∧
      ∀ (I : Type u) [PartialOrder I] [OrderBot I] (x : I → G) (τ : I → ℝ),
        (∀ i j k : I, i ≤ k → j ≤ k → i ≤ j ∨ j ≤ i) →
        x ⊥ = 1 → τ ⊥ = 0 → (∀ i, τ i ≤ η * s) →
        (∀ i j, i ≤ j → d (x i).val (x j).val ≤ τ j - τ i) →
        ∃ F : I → G × G, F ⊥ = 1 ∧ (∀ i, ⁅a,(F i).1⁆ * ⁅b,(F i).2⁆ = x i) ∧
          ∀ i j, i ≤ j → d (F j).1.val (F i).1.val + d (F j).2.val (F i).2.val ≤
            (C / s) * (τ j - τ i) := by
  haveI : CompactSpace G := closedDerived_compact
  obtain ⟨M, C, r, hM, hC, hr, h⟩ := uniform_lifts ρ hc hi
  have hd := rotation_bracket_distance ρ
  have hcont := continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have hdc : Continuous (fun z : K × K => d z.1 z.2) :=
    ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).norm
  refine ⟨M, C, min r (r / C), hM, hC, lt_min hr (div_pos hr hC), ?_⟩
  intro s hs hb
  obtain ⟨a, b, hcost, ho⟩ := h s hs (le_min_iff.mp hb).1
  refine ⟨a, b, hcost, ?_⟩
  intro I _ _ x τ ht hstart hzero hball hx
  have h₁ (i) : 0 ≤ τ i := by
    have he := hx ⊥ i bot_le
    rw [hzero, sub_zero] at he
    exact (hd.nonneg _ _).trans he
  have h₂ (i) : τ i ≤ r * s :=
    (hball i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le)
  have h₃ (i) : (C / s) * τ i ≤ r := by
    have he := (hball i).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
    apply (mul_le_mul_of_nonneg_left he (div_pos hC hs).le).trans
    apply le_of_eq
    field_simp
  exact tree_lift hd hdc (div_pos hC hs).le ho
    (x := x) (τ := τ) ⟨ht, hstart, hzero, h₁, h₂, h₃, hx⟩

end DependentRotations.Mixing.Two
