import DependentRotations.WeakLiftCost

/-!
# A Lipschitz lifting estimate on the unit interval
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
local notation "G" => componentDerived K
local notation "Time" => Set.Icc (0 : ℝ) 1

/-- A single pair lifts every short Lipschitz path on the full real interval. -/
theorem algebraic_path (hc : ∀ y, Continuous fun g : K => ρ g y) (hf : Function.Injective ρ) :
    ∃ M C η : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η →
      ∃ a b : G, d a.val 1 + d b.val 1 ≤ M * s ∧
      ∀ (L : ℝ) (x : Time → G), 0 ≤ L → L ≤ η * s → x ⊥ = 1 →
        (∀ i j, d (x i).val (x j).val ≤ L * |i.val - j.val|) →
        ∃ F : Time → G × G, F ⊥ = 1 ∧ (∀ i, ⁅a,(F i).1⁆ * ⁅b,(F i).2⁆ = x i) ∧
          ∀ i j, d (F i).1.val (F j).1.val + d (F i).2.val (F j).2.val ≤
            (C / s) * L * |i.val - j.val| := by
  obtain ⟨M, C, η, hM, hC, hη, h⟩ := algebraic_tree ρ hc hf
  refine ⟨M, C, η, hM, hC, hη, ?_⟩
  intro s hs hb
  obtain ⟨a, b, hcost, ho⟩ := h s hs hb
  refine ⟨a, b, hcost, ?_⟩
  intro L x hL hbound hx hLip
  let τ (i : Time) := L * i.val
  have hz : τ ⊥ = 0 := by
    change L * 0 = 0
    exact mul_zero _
  have ht (i : Time) : τ i ≤ η * s :=
    (mul_le_of_le_one_right hL i.property.2).trans hbound
  have hxy (i j : Time) (hij : i ≤ j) : d (x i).val (x j).val ≤ τ j - τ i := by
    apply (hLip i j).trans
    rw [abs_of_nonpos (sub_nonpos.mpr (show i.val ≤ j.val from hij))]
    unfold τ
    exact le_of_eq (by ring)
  obtain ⟨F, hF, hi, hh⟩ := ho Time x τ (fun i j _ _ _ => le_total i j) hx hz ht hxy
  refine ⟨F, hF, hi, ?_⟩
  intro i j
  rcases le_total i j with hij | hji
  · have hd := rotation_bracket_distance ρ
    rw [hd.symm (F i).1.val, hd.symm (F i).2.val,
      abs_of_nonpos (sub_nonpos.mpr (show i.val ≤ j.val from hij))]
    apply (hh i j hij).trans
    unfold τ
    exact le_of_eq (by ring)
  · rw [abs_of_nonneg (sub_nonneg.mpr (show j.val ≤ i.val from hji))]
    apply (hh j i hji).trans
    unfold τ
    exact le_of_eq (by ring)

end DependentRotations.Mixing.Two
