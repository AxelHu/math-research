import DependentRotations.WeakUnitBracket

/-!
# One group commutator approximates an entire projected displacement
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

theorem UnitWidth.lift {C : ℝ} (hw : UnitWidth ρ H C) (hC : 0 ≤ C)
    (P : Op →L[ℝ] Op) (hP : ∀ U, P U ∈ bracketPlane ρ H) :
    BracketLift ρ H 1 P := by
  let c := C * ‖P‖
  let A := Real.sqrt c + 2*c + 16*c*Real.sqrt c
  have hc : 0 ≤ c := mul_nonneg hC (norm_nonneg P)
  have hp : 0 ≤ 16*c*Real.sqrt c := by positivity
  have h₁ : Real.sqrt c ≤ A := by unfold A; linarith
  have h₂ : 2*c ≤ A := by unfold A; linarith [Real.sqrt_nonneg c]
  have h₃ : 16*c*Real.sqrt c ≤ A := by unfold A; linarith [Real.sqrt_nonneg c]
  have hA := hp.trans h₃
  refine ⟨A,hA,fun U _ => ?_⟩
  by_cases hz : P U = 0
  · refine ⟨[],by simp,by simp [smallFactors],?_,?_⟩
    · simpa only [bracketProduct,List.map_nil,List.prod_nil,displacement_one,norm_zero]
        using mul_nonneg hA (norm_nonneg U)
    · simpa only [bracketProduct,List.map_nil,List.prod_nil,displacement_one,hz,sub_zero,norm_zero]
        using mul_nonneg (mul_nonneg hA (norm_nonneg U)) (Real.sqrt_nonneg ‖U‖)
  obtain ⟨u,hu,hl,x,y,hx,hy,hm,he⟩ := hw.move (hP U) hz
  have ht : u ≤ c * ‖U‖ := by
    unfold c
    rw [mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left (P.le_opNorm U) hC)
  have hs : Real.sqrt u ≤ Real.sqrt c * Real.sqrt ‖U‖ := by
    rw [← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt ht
  have hs' := hs.trans (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))
  have hxy : bracketProduct [(x,y)] = ⁅x.val,y.val⁆ := by simp [bracketProduct]
  refine ⟨[(x,y)],le_rfl,?_,?_,?_⟩
  · intro p h
    rw [List.mem_singleton] at h
    subst p
    exact ⟨hx.trans hs',hy.trans hs'⟩
  · rw [hxy]
    apply hm.trans
    apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
  · rw [hxy]
    apply he.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 16))
      hs (Real.sqrt_nonneg _) (by positivity)).trans
    calc
      _ = 16*c*Real.sqrt c * ‖U‖ * Real.sqrt ‖U‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
        (Real.sqrt_nonneg _)

end DependentRotations.Mixing.Single
