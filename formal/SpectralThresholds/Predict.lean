import SpectralThresholds.Forecast

/-! The predictor is selected before the unknown orbit. Its bound is uniform. -/

noncomputable section
namespace SpectralThresholds
open Function Finset

variable {A I : Type*} [Fintype I] {b P : ℕ} {T : A → A}
  {τ : Equiv.Perm I} {e : A → ℂ} (g : I → ℂ)

lemma blockLoss_sum (b : ℕ)
    (hT : ∀ x, T^[P] x = x) (hτ : ∀ t, (⇑τ)^[P] t = t)
    (u : I → A) (hu : ∀ t, u (τ t) = T (u t)) :
    ((b : ℝ)-1) * ∑ t, blockLoss T τ e g b P (u t) t =
      b * ((b : ℝ)^P-1) * ∑ t, ‖e (u t)-g t‖^2 := by
  let S := fun t => blockLoss T τ e g b P (u t) t
  have hs (t : I) : b * S t =
      b * ((b : ℝ)^P-1) * ‖e (u t)-g t‖^2 + S (τ t) := by
    unfold S
    rw [hu, blockLoss_cycle T τ e g hT hτ]
  have hh := sum_congr (s₁ := univ) rfl (fun t _ => hs t)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, Equiv.sum_comp τ S] at hh
  unfold S at hh
  linarith only [hh]

/-- Absolute prediction error is bounded by 2b times the quadratic input error.
The same forecast works for every compatible orbit, including short periods. -/
theorem finite_prediction [Fintype A] [Nonempty A] (hb : 2 ≤ b) (hP : 0 < P)
    (hT : ∀ x, T^[P] x = x) (hτ : ∀ t, (⇑τ)^[P] t = t)
    (hu : ∀ x, ‖e x‖ = 1) (he : ∀ x, e (T x) = e x ^ b) :
    ∃ y : I → A, ∀ u : I → A, (∀ t, u (τ t) = T (u t)) →
      ∑ t, ‖e (u t)-e (y t)‖ ≤ 2 * (b:ℝ) * ∑ t, ‖e (u t)-g t‖^2 := by
  let W := blockLoss T τ e g b P
  have hm (t : I) : ∃ y, ∀ x, W y t ≤ W x t := by
    obtain ⟨y, _, h⟩ := exists_min_image univ (fun x => W x t) univ_nonempty
    exact ⟨y, fun x => h x (mem_univ x)⟩
  choose y hy using hm
  refine ⟨y, fun u ho => ?_⟩
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hc : 0 < (b:ℝ)^P-1 := sub_pos.mpr (one_lt_pow₀ hb' hP.ne')
  apply le_of_mul_le_mul_left _ hc
  have h (t) : ((b:ℝ)^P-1) * ‖e (u t)-e (y t)‖ ≤
      (2*((b:ℝ)-1)) * W (u t) t := by
    apply (forecast_pointwise g hb hP hT hτ hu he _ _ t).trans
    change ((b:ℝ)-1) * (W (u t) t + W (y t) t) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (hy t (u t)) (sub_nonneg.mpr hb'.le)]
  have ha := sum_le_sum (s := univ) (fun t _ => h t)
  rw [← mul_sum, ← mul_sum, mul_assoc, blockLoss_sum (e := e) g b hT hτ u ho] at ha
  linarith only [ha]

end SpectralThresholds
