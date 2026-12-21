import PlanarPins.Allowance

/-! The quantified finite conclusion has one exponent loss for every profile and moving depth. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


/-- Choose the shortfall before all finite tests and all approximating
functions. The tolerances of the finite tests themselves can be arbitrary. -/
theorem stable_depths {t η : ℝ} (ht : 1/2 < t) (ht' : t ≤ 2) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/8 ∧ ρ = min η 1*bend t/20 ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ ρ → ∀ f g X : ℝ → ℝ,
        Profile 2 (t-e) f → Profile 2 (source t-e) g → Profile 2 0 X →
        Segments f X → Sampled g X →
        ∀ f' g' : ℝ → ℝ,
          (∀ u ∈ Icc (0:ℝ) 1, |f' u-f u| ≤ η/3) →
          (∀ u ∈ Icc (0:ℝ) 1, |g' u-g u| ≤ η/3) →
          |f' 1-t| ≤ η ∧ |g' 1-source t| ≤ η ∧
            ∀ u ∈ Icc (0:ℝ) 1, pinFloor t u-η ≤ f' u ∧ sourceFloor t u-η ≤ g' u := by
  obtain ⟨ρ,hp,hq,hr,hl⟩ := tolerance_choice ht ht' hη
  refine ⟨ρ,hp,hq,hr,?_⟩
  intro e he he' f g X F G Y A B
  have H := finite_tolerance ht ht' he (min_le_right η 1) (by linarith only [he',hl]) F G Y A B
  exact (H.relax (by linarith only [min_le_left η 1] : 2*min η 1/3 ≤ 2*η/3)).finite_depths

end PlanarPins
