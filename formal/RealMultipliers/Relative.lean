import RealMultipliers.Distortion

/-! Uniform relative error for derivatives on compact subsets. The maximum of
the derivative on a small closed disk absorbs the error, so there is no need
to choose a branch of the complex logarithm. -/
noncomputable section
open Filter Set Topology Function Metric
namespace RealMultipliers

variable {Ω K : Set ℂ} {f : ℂ → ℂ} {x y : ℂ} {δ C : ℝ}

/-- Compare derivatives without any global lower bound for their sizes. -/
theorem relative_on_ball (hδ : 0 < δ) (hC : 0 < C) (hs : C * δ ≤ 1 / 2)
    (ha : AnalyticOnNhd ℂ f (closedBall x δ))
    (hn : ∀ z ∈ closedBall x δ, deriv f z ≠ 0)
    (hb : ∀ z ∈ closedBall x δ, ‖preSchwarzian f z‖ ≤ C)
    (hy : y ∈ closedBall x δ) :
    ‖deriv f y / deriv f x - 1‖ ≤ 2 * C * dist y x := by
  have hx := mem_closedBall_self (x := x) hδ.le
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall x δ).exists_isMaxOn ⟨x, hx⟩
    ha.deriv.continuousOn.norm
  have hbound : ∀ z ∈ closedBall x δ, ‖deriv (deriv f) z‖ ≤ C * ‖deriv f p‖ := by
    intro z hz
    have he : preSchwarzian f z * deriv f z = deriv (deriv f) z := div_mul_cancel₀ _ (hn z hz)
    rw [← he, norm_mul]
    exact mul_le_mul (hb z hz) (hmax hz) (norm_nonneg _) hC.le
  have hdiff : ∀ z ∈ closedBall x δ,
      ‖deriv f z - deriv f x‖ ≤ C * ‖deriv f p‖ * dist z x := by
    intro z hz
    rw [dist_eq_norm]
    exact (convex_closedBall x δ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (ha.deriv w hw).differentiableAt) hbound hx hz
  have hp' : ‖deriv f p‖ ≤ 2 * ‖deriv f x‖ := by
    have hstep := (hdiff _ hp).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hp) (by positivity))
    have hh : C * ‖deriv f p‖ * δ ≤ 1 / 2 * ‖deriv f p‖ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    linarith [hstep.trans hh, norm_sub_norm_le (deriv f p) (deriv f x)]
  rw [div_sub_one (hn x hx), norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (hn x hx))).mpr
  apply (hdiff _ hy).trans
  calc
    _ ≤ C * (2 * ‖deriv f x‖) * dist y x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hC.le) dist_nonneg
    _ = _ := by ring

/-- A single comparison constant and radius for an entire family. -/
theorem relative_on_compact {ι : Type*} {g : ι → ℂ → ℂ} (ho : IsOpen Ω)
    (ha : ∀ i, AnalyticOnNhd ℂ (g i) Ω) (hn : ∀ i, ∀ z ∈ Ω, deriv (g i) z ≠ 0)
    (hb : ∀ J ⊆ Ω, IsCompact J → ∃ C : ℝ, 0 < C ∧
      ∀ i, ∀ z ∈ J, ‖preSchwarzian (g i) z‖ ≤ C)
    (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ i, ∀ x ∈ K, ∀ y, dist y x ≤ δ →
      ‖deriv (g i) y / deriv (g i) x - 1‖ ≤ C * dist y x := by
  obtain ⟨r, hr, he⟩ := hK.exists_cthickening_subset_open ho hsub
  obtain ⟨M, hM, hbound⟩ := hb _ he hK.cthickening
  let d := min r ((1/2) / M)
  have hd : 0 < d := by unfold d; positivity
  have hs : M * d ≤ 1 / 2 := by rw [mul_comm]; exact (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨d, 2*M, hd, by positivity, fun i x hx y hy => ?_⟩
  have hball : closedBall x d ⊆ cthickening r K :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (closedBall_subset_cthickening hx r)
  exact relative_on_ball hd hM hs ((ha i).mono (hball.trans he))
    (fun _ hz => hn i _ (he (hball hz))) (fun _ hz => hbound i _ (hball hz)) hy

theorem Family.relative_derivatives {ι : Type*} [Finite ι] {φ : ι → ℂ → ℂ}
    (F : Family Ω φ) (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ w : List ι, ∀ x ∈ K, ∀ y, dist y x ≤ δ →
      ‖deriv (word φ w) y / deriv (word φ w) x - 1‖ ≤ C * dist y x :=
  relative_on_compact F.domain.op F.hol (fun w _ hz => F.word_regular w hz)
    (fun _ hs hc => F.distortion hc hs) hK hsub

end RealMultipliers
