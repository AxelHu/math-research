import ConditionalPowers.StoppedPhysicalPower
import Mathlib.Tactic
noncomputable section
open scoped ENNReal
namespace ConditionalPowers.AbsorbSourceLoss

/-- Positive upper bounds for discarded OLD prefix weights and missing
fresh mass enter with their own powers. Only their minimum and the
physical band exponent are used in the final power for the original law. -/
theorem combine {β e₁ e₂ : ℝ} (hβ : 0<β) (h1 : 0<e₁) (h2 : 0<e₂)
    (H Q C₁ C₂ : ℝ≥0∞) (hH : H<∞) (hQ : Q<∞) (hC₁ : C₁<∞) (hC₂ : C₂<∞) :
    let d := min (min 1 (β/4)) (min e₁ e₂)
    0<d ∧ ∃ K : ℝ≥0∞,K<∞ ∧ ∀ M : ℝ,1≤M → ∀ t s₁ s₂ : ℝ≥0∞,
      t≤H*ENNReal.ofReal (M^(-min 1 (β/4)))+Q*(s₁+s₂) →
      s₁≤C₁*ENNReal.ofReal (M^(-e₁)) → s₂≤C₂*ENNReal.ofReal (M^(-e₂)) →
      t≤K*ENNReal.ofReal (M^(-d)) := by
  intro d
  refine ⟨lt_min (lt_min (by norm_num) (by positivity)) (lt_min h1 h2),H+Q*(C₁+C₂),
    ENNReal.add_lt_top.mpr ⟨hH,ENNReal.mul_lt_top hQ (ENNReal.add_lt_top.mpr ⟨hC₁,hC₂⟩)⟩,?_⟩
  intro M hM t s₁ s₂ ht hs₁ hs₂
  have h (c : ℝ) (hd : d≤c) : ENNReal.ofReal (M^(-c))≤ENNReal.ofReal (M^(-d)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg hd))
  have ha := h (min 1 (β/4)) (min_le_left _ _)
  have hb := h e₁ ((min_le_right _ _).trans (min_le_left _ _))
  have hc := h e₂ ((min_le_right _ _).trans (min_le_right _ _))
  refine ht.trans ?_
  rw [add_mul,mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_right ha _) (mul_le_mul_right (add_le_add
    (hs₁.trans (mul_le_mul_right hb _)) (hs₂.trans (mul_le_mul_right hc _))) _)

#print axioms combine
end ConditionalPowers.AbsorbSourceLoss
