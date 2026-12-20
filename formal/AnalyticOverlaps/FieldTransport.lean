import AnalyticOverlaps.FieldQuadratic

/-!
# Transport of first-order translations by one analytic map

A uniform quadratic Taylor bound gives one error estimate valid
for either sign of the real step.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {H : ℂ → ℂ} {K S : Set ℂ} {r C θ : ℝ} {x y t : ℂ}

lemma UniformJet.transport (h : UniformJet H K S r C) (hx : x ∈ K)
    (ht : t ≠ 0) (hs : 2 * ‖t‖ ≤ r) (hy : ‖y - x‖ ≤ 2 * ‖t‖)
    (he : ‖(y - x) / t - 1‖ ≤ θ) :
    y ∈ S ∧ ‖(H y - H x) / t - deriv H x‖ ≤ 4 * C * ‖t‖ + C * θ := by
  have hc := h.positive
  have htp := norm_pos_iff.mpr ht
  have hm : y ∈ closedBall x r := by rw [mem_closedBall, dist_eq_norm]; exact hy.trans hs
  refine ⟨h.room x hx hm, ?_⟩
  have herr : ‖(H y - H x - deriv H x * (y - x)) / t‖ ≤ 4 * C * ‖t‖ := by
    rw [norm_div, div_le_iff₀ htp]
    exact (h.error x hx y hm).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hy 2) hc.le).trans (le_of_eq (by ring)))
  have heq : (H y - H x) / t - deriv H x =
      (H y - H x - deriv H x * (y - x)) / t + deriv H x * ((y - x) / t - 1) := by
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add herr (mul_le_mul (h.slope _ hx) he (norm_nonneg _) hc.le)

/-- One orientation of an analytic comparison, allowing either sign
of the steps. -/
structure Shift (U : MapSeq) (T : ℕ → ℂ) (R : ℝ) : Prop where
  tends : Tendsto T atTop (𝓝 0)
  nonzero : ∀ᶠ j : ℕ in atTop, T j ≠ 0
  estimate : ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧ ∀ᶠ j : ℕ in atTop,
    AnalyticOnNhd ℂ (U j) (closedBall 0 R) ∧
    (∀ z ∈ closedBall 0 R, ‖U j z - z‖ ≤ 2 * ‖T j‖) ∧
    (∀ z ∈ closedBall 0 R, ‖(U j z - z) / T j - 1‖ ≤ θ j)

variable {P Q W G U V : MapSeq} {R : ℝ}

def steps (G W : MapSeq) (j : ℕ) := step (G j) (W j)

lemma Translations.up (h : Translations P Q W G U V R) : Shift U (steps G W) R := by
  obtain ⟨θ, ht, he⟩ := h.estimates
  refine ⟨h.small, h.nondegenerate.mono (fun _ hj => hj.2.2.1), fun j => 9 * θ j,
    by simpa only [mul_zero] using ht.const_mul 9, ?_⟩
  exact he.mono fun _ hj => ⟨hj.analytic, hj.displacement, hj.relative⟩

lemma Translations.down (h : Translations P Q W G U V R) :
    Shift V (fun j => -steps G W j) R := by
  obtain ⟨θ, ht, he⟩ := h.estimates
  refine ⟨by simpa only [neg_zero] using h.small.neg,
    h.nondegenerate.mono (fun _ hj => neg_ne_zero.mpr hj.2.2.1),
    fun j => 9 * θ j, by simpa only [mul_zero] using ht.const_mul 9, ?_⟩
  filter_upwards [he] with j hj
  exact ⟨hj.analyticRev, fun z hz => by rw [norm_neg]; exact hj.displacementRev z hz,
    hj.relativeRev⟩

end AnalyticOverlaps.Field
