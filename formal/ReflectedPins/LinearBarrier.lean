import ReflectedPins.LinearThreshold
import ReflectedPins.FullCharge

/-! A strictly positive normalized error on every observed path, uniformly under perturbations. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


open Shear
variable {p n : ℕ} {q s t w : ℝ}

def combined (p : ℕ) (q : ℝ) := max (roundedGamma p q) (3*q/16)

theorem Nearby.combined_threshold (P : Nearby p q s t) (ht : (p:ℝ)/2 < t)
    (hq : q ≤ p) (hp : 0 < rate p q) :
    critical (p+1) s t (combined p q) ≤ 0 := by
  unfold combined
  rcases le_total (roundedGamma p q) (3*q/16) with h|h
  · rw [max_eq_right h]
    exact P.linear_threshold ht hp
  rw [max_eq_left h]
  exact P.rounded_threshold ht hq hp

namespace Path

theorem fine_linear (P : Path n p) (A : Tuning p w)
    (hq : 0 < q) (h₁ : q ≤ p) (hp : 0 ≤ rate p q) (ht : (p:ℝ)/2 ≤ t)
    (hw : 0 < w) (he : 5*P.error q s t ≤ A.δ*n) :
    critical (p+1) s t (3*q/16)*n ≤ Rows.Joint.linearFactor q*(w*n) := by
  let T := P.sample s t hq.le h₁
  exact T.terminal.finite_linear A hw he ht hq hp T.integral

/-- No sequence of finite paths can make all normalized errors small
at once, even after a fixed small reduction in the three exponents. -/
theorem linear_barrier (hq : q = min s (min t (p:ℝ))) (hh : (p:ℝ)/2 < q)
    (ht : 0 < critical (p+1) s t (3*q/16)) :
    ∃ η : ℝ, 0 < η ∧ ∀ q' s' t' : ℝ, q-η ≤ q' → s-η ≤ s' → t-η ≤ t' →
      0 ≤ q' → q' ≤ p → ∀ (n : ℕ) (P : Path n p), η*n < P.error q' s' t' := by
  by_contra! h
  have ht' : q ≤ t := hq.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb : Nearby p q s t := by
    intro ε he
    refine ⟨max 0 (q-ε),s-ε,t-ε,le_max_right _ _,le_refl _,le_refl _,?_⟩
    intro δ hd
    obtain ⟨q',s',t',h₁,h₂,h₃,h₄,h₅,m,T,hT⟩ := h (min ε δ) (lt_min he hd)
    have hu := min_le_left ε δ
    have hv := min_le_right ε δ
    refine ⟨m,T.error q' s' t',hT.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)),?_⟩
    exact ⟨(T.sample s' t' h₄ h₅).weaken (le_max_left _ _)
      (max_le h₄ (by linarith only [hu,h₁])) (by linarith only [hu,h₂])
      (by linarith only [hu,h₃])⟩
  exact ht.not_ge (hb.linear_threshold (hh.trans_le ht') (by unfold rate;linarith only [hh]))


theorem combined_barrier (hq : q = min s (min t (p:ℝ))) (hh : (p:ℝ)/2 < q)
    (ht : 0 < critical (p+1) s t (combined p q)) :
    ∃ η : ℝ, 0 < η ∧ ∀ q' s' t' : ℝ, q-η ≤ q' → s-η ≤ s' → t-η ≤ t' →
      0 ≤ q' → q' ≤ p → ∀ (n : ℕ) (P : Path n p), η*n < P.error q' s' t' := by
  unfold combined at ht
  rcases le_total (roundedGamma p q) (3*q/16) with h|h
  · rw [max_eq_right h] at ht
    exact linear_barrier hq hh ht
  rw [max_eq_left h] at ht
  exact rounded_barrier hq hh ht

end Path

end ReflectedPins
