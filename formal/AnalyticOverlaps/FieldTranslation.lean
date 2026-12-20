import AnalyticOverlaps.FieldInverse

/-!
# Quantitative inverse comparisons

A pair of normalized charts separated by a nearly constant displacement
gives two mutually inverse branches. The Taylor error is relative to the
displacement itself and remains small even when the latter has no lower
bound in terms of word length.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Set Metric Function

def compareOn (F H : ℂ → ℂ) (R : ℝ) := chartInv F R ∘ H

/-- The equation is exact on the prescribed disk. Areas outside the
disk impose no condition on the total function used to represent U. -/
structure Translation (F H U : ℂ → ℂ) (R ε : ℝ) (τ : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ U (closedBall 0 R)
  inside : MapsTo U (closedBall 0 R) (ball 0 (2 * R))
  equation : ∀ z ∈ closedBall 0 R, F (U z) = H z
  displacement : ∀ z ∈ closedBall 0 R, ‖U z - z‖ ≤ 2 * ‖τ‖
  remainder : ∀ z ∈ closedBall 0 R, ‖U z - z - τ‖ ≤ 3 * ε * ‖τ‖

variable {F H U V : ℂ → ℂ} {R ε : ℝ} {τ : ℂ}

lemma Translation.relative (h : Translation F H U R ε τ) (hne : τ ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ‖(U z - z) / τ - 1‖ ≤ 3 * ε := by
  rw [← div_self hne, ← sub_div, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (h.remainder z hz)

lemma Chart.inverse_error (hF : Chart F R ε) {z u : ℂ}
    (hz : z ∈ closedBall 0 R) (hu : u ∈ closedBall 0 (2 * R))
    (hg : ‖F u - F z - τ‖ ≤ ε * ‖τ‖) :
    ‖u - z‖ ≤ 2 * ‖τ‖ ∧ ‖u - z - τ‖ ≤ 3 * ε * ‖τ‖ := by
  have hdiff : ‖u - z - τ‖ ≤ ε * ‖u - z‖ + ε * ‖τ‖ := by
    rw [show u - z - τ = (u - F u - (z - F z)) + (F u - F z - τ) by ring]
    exact (norm_add_le _ _).trans (add_le_add (hF.defect hu (hF.enlarge hz)) hg)
  have hd : ‖u - z‖ ≤ 2 * ‖τ‖ := by
    linarith [norm_sub_norm_le (u - z) τ, norm_nonneg τ,
      mul_le_mul_of_nonneg_right hF.small (norm_nonneg (u - z)),
      mul_le_mul_of_nonneg_right hF.small (norm_nonneg τ)]
  exact ⟨hd, by linarith [mul_le_mul_of_nonneg_left hd hF.nonneg]⟩

theorem Chart.translation (hF : Chart F R ε)
    (hH : AnalyticOnNhd ℂ H (closedBall 0 R)) (ht : ‖τ‖ ≤ R / 8)
    (hg : ∀ z ∈ closedBall 0 R, ‖H z - F z - τ‖ ≤ ε * ‖τ‖) :
    Translation F H (compareOn F H R) R ε τ := by
  have hp (z : ℂ) (hz : z ∈ closedBall 0 R) :
      compareOn F H R z ∈ ball 0 (2 * R) ∧ F (compareOn F H R z) = H z := by
    apply hF.preimage hz
    linarith [norm_sub_norm_le (H z - F z) τ, hg z hz, hF.radius,
      mul_le_mul_of_nonneg_right hF.small (norm_nonneg τ)]
  have hb (z : ℂ) (hz : z ∈ closedBall 0 R) :=
    hF.inverse_error hz (ball_subset_closedBall (hp z hz).1)
      (show ‖F (compareOn F H R z) - F z - τ‖ ≤ ε * ‖τ‖ by
        rw [(hp z hz).2]
        exact hg z hz)
  refine ⟨?_, fun z hz => (hp z hz).1, fun z hz => (hp z hz).2,
    fun z hz => (hb z hz).1, fun z hz => (hb z hz).2⟩
  intro z hz
  have h := hF.analytic_inverse (hp z hz).1
  rw [(hp z hz).2] at h
  exact h.comp (hH z hz)

lemma Chart.both (hF : Chart F R ε) (hH : Chart H R ε) (ht : ‖τ‖ ≤ R / 8)
    (hg : ∀ z ∈ closedBall 0 R, ‖H z - F z - τ‖ ≤ ε * ‖τ‖) :
    Translation F H (compareOn F H R) R ε τ ∧
    Translation H F (compareOn H F R) R ε (-τ) := by
  refine ⟨hF.translation (hH.analytic.mono fun _ hz => hH.enlarge hz) ht hg,
    hH.translation (hF.analytic.mono fun _ hz => hF.enlarge hz) (by rwa [norm_neg]) ?_⟩
  intro z hz
  rw [show F z - H z - -τ = -(H z - F z - τ) by ring, norm_neg, norm_neg]
  exact hg z hz

lemma Translation.inverse (hU : Translation F H U R ε τ)
    (hV : Translation H F V R ε (-τ)) (hH : Chart H R ε)
    (ht : ‖τ‖ ≤ R / 8) : LeftInvOn V U (closedBall 0 (R / 2)) := by
  intro z hz
  have hz' : z ∈ closedBall 0 R :=
    closedBall_subset_closedBall (by linarith [hH.radius]) hz
  have hUz : U z ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff]
    linarith [mem_closedBall_zero_iff.mp hz, norm_sub_norm_le (U z) z,
      hU.displacement z hz', hH.radius]
  apply hH.injOn (ball_subset_closedBall (hV.inside hUz)) (hH.enlarge hz')
  rw [hV.equation _ hUz, hU.equation z hz']

end AnalyticOverlaps.Field
