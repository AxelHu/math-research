import GaussianPins.ExactPins.Interval

/-! Exact rational attainment with a common residual set. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric MeasureTheory Measure Set
open scoped NNReal ENNReal

variable {p q k : ℕ}

theorem rational_window (h₁ : q<p) (h₂ : p<2*q) (hk : 38≤k) :
    Admissible (q*k) (5^(p*k)) := by
  have hq : 1≤q := by omega
  have hc := Nat.mul_le_mul_right k hq
  have ha := Nat.mul_le_mul_right k (show q+1≤p from h₁)
  have hb := Nat.mul_le_mul_right k (show p+1≤2*q from h₂)
  rw [one_mul] at hc
  rw [Nat.add_mul,one_mul] at ha hb
  rw [mul_assoc 2 q k] at hb
  exact ⟨by omega,Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem rational_pair (h₁ : q<p) (h₂ : p<2*q) (hk : 38≤k) :
    ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=(p:ℝ)/q ∧
      Matched common (baseOf (q*k)) (5^(p*k)) s := by
  obtain ⟨s,hl,hu,he,h⟩ := interval_matched (rational_window h₁ h₂ hk)
  refine ⟨s,hl,hu,?_,h⟩
  have hq : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hl' : 0<Real.log 5 := Real.log_pos (by norm_num)
  rw [he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow]
  push_cast
  field_simp

theorem matched_rational_dimensions :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ p q k : ℕ, q<p → p<2*q → 38≤k →
      ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=(p:ℝ)/q ∧
        Matched G ((⟨3,4⟩:ℂ)^(q*k)) (5^(p*k)) s :=
  ⟨common,common_residual.1,common_residual.2,fun _ _ _ => rational_pair⟩

end ExactPins
