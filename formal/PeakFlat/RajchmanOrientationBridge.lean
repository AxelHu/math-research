import PeakFlat.ActualProjectionReduction

/-! Translate the usual transverse Rajchman estimate into the exact
relative-error hypothesis for every Fourier extremizing sequence. -/
noncomputable section
namespace PeakFlat.RajchmanOrientationBridge
open MeasureTheory Filter Topology PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

theorem transverse_limit_of_wedge_decay (W : Submodule ℝ V) (ν : Measure V)
    (hθ : 0<peakHeight ν)
    (hDecay : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ x : V,
      max R (ε*‖W.starProjection x‖)≤‖x-W.starProjection x‖ → ‖fourier ν x‖<ε)
    (ξ : ℕ→V) (hξ : Tendsto (fun n=>‖ξ n‖) atTop atTop)
    (hPeak : Tendsto (fun n=>‖fourier ν (ξ n)‖) atTop (𝓝 (peakHeight ν))) :
    Tendsto (fun n=>‖ξ n-W.starProjection (ξ n)‖/‖ξ n‖) atTop (𝓝 0) := by
  refine (tendsto_order.mpr ⟨fun a ha=>Eventually.of_forall (fun n=>ha.trans_le (by positivity)),?_⟩)
  intro ε hε
  let δ := min ε (peakHeight ν/2)
  have hδ : 0<δ := lt_min hε (by positivity)
  have hδθ : δ<peakHeight ν := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨R,hR⟩ := hDecay δ hδ
  have hN := hξ.eventually (eventually_ge_atTop (max 1 (R/δ)))
  have hH := (tendsto_order.mp hPeak).1 δ hδθ
  filter_upwards [hN,hH] with n hn hh
  have hNorm : 0<‖ξ n‖ := one_pos.trans_le ((le_max_left _ _).trans hn)
  by_contra! H
  have hL := (le_div_iff₀ hNorm).mp H
  have hL' : δ*‖ξ n‖≤‖ξ n-W.starProjection (ξ n)‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hNorm.le).trans hL
  have hP := W.norm_starProjection_apply_le (ξ n)
  have hR' : R≤ ‖ξ n-W.starProjection (ξ n)‖ :=
    ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hn)).trans (by simpa [mul_comm] using hL')
  have hD := hR (ξ n) (max_le hR' ((mul_le_mul_of_nonneg_left hP hδ.le).trans hL'))
  exact (not_lt_of_ge hh.le) hD

#print axioms transverse_limit_of_wedge_decay
end PeakFlat.RajchmanOrientationBridge
