import AnalyticOverlaps.FieldSlope

/-!
# Limits of moving divided differences

Both endpoints and the index may be selected by an arbitrary filter.
No lower bound on the distance between the endpoints is used.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {α : Type*} {l : Filter α} {n : α → ℕ} {u v : α → ℂ}
variable {x : ℂ} {Ω : Set ℂ} {F : MapSeq} {f : ℂ → ℂ}

lemma fixed_dslope_tendsto (hf : AnalyticOnNhd ℂ f Ω) (ho : IsOpen Ω) (hx : x ∈ Ω)
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun p => dslope f (u p) (v p)) l (𝓝 (deriv f x)) := by
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let K := closedBall x (s / 2)
  have hk : K ⊆ Ω := (closedBall_subset_ball (by linarith : s / 2 < s)).trans hs'
  obtain ⟨r, C, hjet⟩ := uniform_jet hf ho (isCompact_closedBall _ _) hk
  have ht : Tendsto (fun p => ‖v p - u p‖) l (𝓝 0) := by
    simpa using (hv.sub hu).norm
  have he : Tendsto (fun p => dslope f (u p) (v p) - deriv f (u p)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun p => C * ‖v p - u p‖) l (𝓝 0) by
      simpa using ht.const_mul C)
    filter_upwards [hu.eventually (closedBall_mem_nhds x (by positivity : 0 < s / 2)),
      ht.eventually (gt_mem_nhds hjet.radius)] with p hp hp'
    exact hjet.divided hp (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hp'.le))
  simpa [Function.comp_def] using he.add ((hf.deriv _ hx).continuousAt.tendsto.comp hu)

theorem AnalyticLimit.divided (h : AnalyticLimit Ω F f) (ho : IsOpen Ω) (hx : x ∈ Ω)
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun p => dslope (F (n p)) (u p) (v p)) l (𝓝 (deriv f x)) := by
  have he : Tendsto (fun p => dslope (F (n p)) (u p) (v p) - dslope f (u p) (v p))
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, hr, hbound⟩ := h.slope_error ho hx (show 0 < ε / 2 by positivity)
    filter_upwards [hn.eventually hbound, hu.eventually (ball_mem_nhds x hr),
      hv.eventually (ball_mem_nhds x hr)] with p hp h₁ h₂
    rw [dist_zero_right]
    exact (hp _ h₁ _ h₂).trans_lt (by linarith)
  simpa using he.add (fixed_dslope_tendsto h.analytic ho hx hu hv)

end AnalyticOverlaps.Field
