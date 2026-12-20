import HolomorphicOverlaps.PlaneLogSlope

/-!
# One geometric scale for the two profile estimates
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

structure ScaleRoom (r σ d C R U : ℝ) : Prop where
  input : 0 < R
  cauchy : 0 < C
  norm : R ≤ U
  image : C * R ≤ U
  slope : slopeCost σ C r * R * d ≤ U

variable {r σ d C R U L a θ : ℝ} {m : ℕ}

lemma scale_room (r σ d : ℝ) (hc : 0 < C) (hr : 0 < R) :
    ∃ U, ScaleRoom r σ d C R U :=
  ⟨max R (max (C * R) (slopeCost σ C r * R * d)), hr, hc,
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

lemma ScaleRoom.positive (hu : ScaleRoom r σ d C R U) : 0 < U := hu.input.trans_le hu.norm

lemma ScaleRoom.room (hu : ScaleRoom r σ d C R U) (hl : 0 < L)
    (ht : Ready σ d U r 0 L a θ m) : 2 * R * L ^ m ≤ r := by
  exact (mul_le_mul_of_nonneg_right (by linarith [hu.norm, hu.input] : 2 * R ≤ 4 * U)
    (pow_nonneg hl.le _)).trans ht.room

lemma ScaleRoom.variation (hu : ScaleRoom r σ d C R U) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hd : 0 < d) (hl : 0 < L)
    (ht : Ready σ d U r 0 L a θ m) :
    2 * (slopeCost σ C r * (2 : ℝ)^m) * (2 * R * L ^ m) ≤ θ := by
  let ε := d * σ ^ m / 4
  have he : 0 < ε := by unfold ε; positivity
  have hed : ε ≤ d := by
    unfold ε
    linarith [mul_le_of_le_one_right hd.le (pow_le_one₀ hσ.le hσ' (n := m))]
  have hcost := slopeCost_pos σ C hr
  have hv := hu.input
  have hp := hu.positive
  have ha : slopeCost σ C r * R * ε ≤ 2 * U :=
    (mul_le_mul_of_nonneg_left hed (by positivity)).trans
      (hu.slope.trans (by linarith))
  refine le_trans ?_ ht.variation
  change _ ≤ 2 * ((2 : ℝ)^m / ε) * (4 * U * L ^ m)
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ he]
  have hp' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ 4 * (2 : ℝ)^m * L^m by positivity)
  linarith only [hp']

lemma error_scale {μ : ℂ} (hμ : μ ≠ 0) (hm : ‖μ‖ < 1) (hσ : 0 < σ)
    (hσ' : σ ≤ 1) (hd : 0 < d) (hr : 0 < r) (hu : 0 < U)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ (k : ℕ) (θ : ℕ → ℝ), 0 < k ∧ Tendsto θ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, Ready σ d U r 0 (‖μ‖^k) a (θ m) m := by
  have hp := norm_pos_iff.mpr hμ
  obtain ⟨k, hk, h₁, h₂⟩ := linear_power (a := ‖μ‖) (by rwa [abs_of_pos hp])
    (by rwa [abs_of_pos hp]) hσ
  rw [abs_of_pos hp] at h₁ h₂
  exact ⟨k, _, hk, zoomError_limit h₁ h₂ hσ', ready_eventually h₁ h₂ hσ' hd hu hr le_rfl
    ha.le ha'⟩

end HolomorphicOverlaps
