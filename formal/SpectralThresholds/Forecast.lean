import SpectralThresholds.Loss

/-! A finite-state forecast from any approximate orbit. -/

noncomputable section
namespace SpectralThresholds
open Finset Function

variable {A I : Type*} [Fintype A] [Fintype I] {b P : ℕ} {T : A → A}
  {τ : Equiv.Perm I} {e : A → ℂ} (g : I → ℂ)

lemma forced_nonpos {X : Type*} [Fintype X] {B : ℝ} (hb : 1 < B)
    (F : X → X) (d : X → ℝ) (h : ∀ x, B * d x ≤ d (F x)) (x : X) : d x ≤ 0 := by
  obtain ⟨y, _, hm⟩ := exists_max_image (univ : Finset X) d ⟨x, mem_univ x⟩
  apply (hm x (mem_univ x)).trans
  by_contra! hy
  exact (lt_of_lt_of_le (lt_mul_of_one_lt_left hy hb) (h y)).not_ge (hm _ (mem_univ _))

theorem forecast_pointwise (hb : 2 ≤ b) (hP : 0 < P)
    (hT : ∀ x, T^[P] x = x) (hτ : ∀ t, (⇑τ)^[P] t = t)
    (hu : ∀ x, ‖e x‖ = 1) (he : ∀ x, e (T x) = e x ^ b)
    (x y : A) (t : I) :
    ((b : ℝ)^P-1) * ‖e x-e y‖ ≤
      (b-1 : ℝ) * (blockLoss T τ e g b P x t + blockLoss T τ e g b P y t) := by
  let W := blockLoss T τ e g b P
  let c := (b : ℝ)^P-1
  let D : A × A × I → ℝ := fun p =>
    c * ‖e p.1-e p.2.1‖ - (b-1 : ℝ) * (W p.1 p.2.2 + W p.2.1 p.2.2)
  let F : A × A × I → A × A × I := fun p => (T p.1, T p.2.1, τ p.2.2)
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hc : 0 ≤ c := sub_nonneg.mpr (one_lt_pow₀ hb' hP.ne').le
  have h (p) : b * D p ≤ D (F p) := by
    rcases p with ⟨u,v,s⟩
    have h₁ := mul_le_mul_of_nonneg_left (chord_step (hu u) (hu v) b) hc
    have h₂ := mul_le_mul_of_nonneg_left (chord_cost (e u) (e v) (g s))
      (show 0 ≤ c * b * ((b : ℝ)-1) from
        mul_nonneg (mul_nonneg hc (Nat.cast_nonneg b)) (sub_nonneg.mpr hb'.le))
    have h₃ := congrArg (fun r : ℝ => r * ((b : ℝ)-1))
      (blockLoss_cycle (b := b) T τ e g hT hτ u s)
    have h₄ := congrArg (fun r : ℝ => r * ((b : ℝ)-1))
      (blockLoss_cycle (b := b) T τ e g hT hτ v s)
    dsimp only [F, D, c, W] at *
    rw [he,he]
    linarith only [h₁,h₂,h₃,h₄]
  exact sub_nonpos.mp (forced_nonpos hb' F D h (x,y,t))

end SpectralThresholds
