import AnalyticOverlaps.FieldMoving

/-!
# Divided differences including the diagonal

Schwarz controls the divided difference of the error on a smaller
disk, even if the two evaluation points coincide.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {f g : ℂ → ℂ} {x y : ℂ} {r C ε : ℝ}

lemma dslope_subtract (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    dslope (fun z => f z - g z) x y = dslope f x y - dslope g x y := by
  by_cases he : y = x
  · subst y
    rw [dslope_same, dslope_same, dslope_same]
    exact (hf.hasDerivAt.sub hg.hasDerivAt).deriv
  simp only [dslope_of_ne _ he, slope_def_field]
  ring

lemma dslope_residual (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball x r))
    (hg : AnalyticOnNhd ℂ g (ball x r))
    (he : ∀ z ∈ ball x r, ‖f z - g z‖ ≤ ε) (hy : y ∈ ball x r) :
    ‖dslope f x y - dslope g x y‖ ≤ (2 * ε) / r := by
  have hx := mem_ball_self (x := x) hr
  rw [← dslope_subtract (hf x hx).differentiableAt (hg x hx).differentiableAt]
  apply Complex.norm_dslope_le_div_of_mapsTo_ball (hf.sub hg).differentiableOn _ hy
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  simp only [Pi.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith [he z hz, he x hx])

lemma UniformJet.divided {K Ω : Set ℂ} (h : UniformJet f K Ω r C)
    (hx : x ∈ K) (hy : y ∈ closedBall x r) :
    ‖dslope f x y - deriv f x‖ ≤ C * ‖y - x‖ := by
  by_cases he : y = x
  · simp [he]
  have hp := sub_ne_zero.mpr he
  have ht : dslope f x y - deriv f x =
      (f y - f x - deriv f x * (y - x)) / (y - x) := by
    rw [dslope_of_ne _ he, slope_def_field]
    field_simp
  rw [ht, norm_div, div_le_iff₀ (norm_pos_iff.mpr hp)]
  exact (h.error x hx y hy).trans (le_of_eq (by ring))

variable {Ω : Set ℂ} {F : MapSeq}

lemma AnalyticLimit.slope_error (h : AnalyticLimit Ω F f)
    (ho : IsOpen Ω) (hx : x ∈ Ω) (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ j : ℕ in atTop, ∀ u ∈ ball x r, ∀ v ∈ ball x r,
      ‖dslope (F j) u v - dslope f u v‖ ≤ ε := by
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let K := closedBall x (s / 2)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hk : K ⊆ Ω := (closedBall_subset_ball (by linarith : s / 2 < s)).trans hs'
  refine ⟨s / 8, by positivity, ?_⟩
  filter_upwards [h.eventually K hc hk,
    (Metric.tendstoUniformlyOn_iff.mp (h.limit K hc hk)) (ε * (s / 4) / 2)
      (by positivity)] with j hj he' u hu v hv
  have hsub : ball u (s / 4) ⊆ K := by
    intro z hz
    apply mem_closedBall.mpr
    linarith [dist_triangle z u x, mem_ball.mp hz, mem_ball.mp hu]
  have hmem : v ∈ ball u (s / 4) := by
    apply mem_ball.mpr
    linarith [dist_triangle v x u, mem_ball.mp hv, mem_ball.mp hu, dist_comm x u]
  have hb (z : ℂ) (hz : z ∈ ball u (s / 4)) : ‖F j z - f z‖ ≤ ε * (s / 4) / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact (he' _ (hsub hz)).le
  exact (dslope_residual (by positivity) (hj.mono hsub)
    (h.analytic.mono (hsub.trans hk)) hb hmem).trans (le_of_eq (by field_simp))

end AnalyticOverlaps.Field
