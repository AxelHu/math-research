import DependentRotations.WeakSigned

/-!
# Lifting a single coordinate of a bracket expansion
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K)

local notation "Op" => E →L[ℝ] E

def BracketLift (q : ℕ) (P : Op → Op) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ U : Op, ‖U‖ ≤ 1 → ∃ l : List (H × H),
    l.length ≤ q ∧ smallFactors (rotationDist ρ) l (A * Real.sqrt ‖U‖) ∧
    ‖displacement ρ (bracketProduct l)‖ ≤ A * ‖U‖ ∧
    ‖displacement ρ (bracketProduct l) - P U‖ ≤ A * ‖U‖ * Real.sqrt ‖U‖

theorem zero_lift : BracketLift ρ H 0 (fun _ => 0) := by
  refine ⟨0,le_rfl,fun U _ => ⟨[],le_rfl,?_,?_,?_⟩⟩
  · simp [smallFactors]
  · simp [bracketProduct,displacement_one]
  · simp [bracketProduct,displacement_one]

variable {ρ H} {Z : E →L[ℝ] E}

theorem coordinate_lift (hZ : Z ∈ tangentBrackets ρ H) (φ : Op →L[ℝ] ℝ) :
    BracketLift ρ H 1 (fun U => φ U • Z) := by
  let c := ‖φ‖
  let A := Real.sqrt c + 2*c + 16*c*Real.sqrt c
  have hc : 0 ≤ c := norm_nonneg φ
  have hp : 0 ≤ 16*c*Real.sqrt c := by positivity
  have h₁ : Real.sqrt c ≤ A := by unfold A; linarith
  have h₂ : 2*c ≤ A := by unfold A; linarith [Real.sqrt_nonneg c]
  have h₃ : 16*c*Real.sqrt c ≤ A := by unfold A; linarith [Real.sqrt_nonneg c]
  refine ⟨A,hp.trans h₃,fun U _ => ?_⟩
  have ht : |φ U| ≤ c * ‖U‖ := by simpa only [Real.norm_eq_abs] using φ.le_opNorm U
  have hs : Real.sqrt |φ U| ≤ Real.sqrt c * Real.sqrt ‖U‖ := by
    rw [← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt ht
  have hs' := hs.trans (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))
  obtain ⟨x,y,hx,hy,hm,he⟩ := signed_bracket hZ (φ U)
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

end DependentRotations.Mixing
