import HolomorphicOverlaps.PlanePhase

/-!
# From comparisons on a disk to genuine inverse branches on the domain

Only the two word equations are used on the original domain. Analytic
extensions of the positive words need not themselves be global letters.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Metric Topology

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}
  {p q : ℕ → List ι} {P Q U V : MapSeq} {T : ℕ → ℂ} {R : ℝ}

lemma eventual_interior (ho : IsOpen Ω) {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ Ω)
    (ht : Tendsto T atTop (𝓝 0))
    (hu : ∀ᶠ j in atTop, ∀ z ∈ K, ‖U j z - z‖ ≤ 2 * ‖T j‖) :
    ∀ᶠ j in atTop, MapsTo (U j) K Ω := by
  obtain ⟨r, hr, hs⟩ := hc.exists_thickening_subset_open ho hk
  have hh : Tendsto (fun j => 2 * ‖T j‖) atTop (𝓝 0) := by
    simpa using ht.norm.const_mul (2 : ℝ)
  filter_upwards [hu, hh.eventually (gt_mem_nhds hr)] with j hj hv z hz
  apply hs
  refine mem_thickening_iff.mpr ⟨z, hz, ?_⟩
  rw [dist_eq_norm]
  exact (hj z hz).trans_lt hv

theorem complex_motion_of_pairs (ho : IsOpen Ω) (hr : 0 < R)
    (hΩ : Ω ⊆ closedBall 0 (R / 2)) (hl : ∀ j, (p j).length = (q j).length)
    (hp : ∀ᶠ j in atTop, EqOn (P j) (word φ (p j)) Ω ∧ EqOn (Q j) (word φ (q j)) Ω)
    (ht : Tendsto T atTop (𝓝 0)) (hn : ∀ᶠ j in atTop, T j ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ θ < ε,
      InversePair (P j) (Q j) (U j) (V j) R θ (T j)) :
    ComplexMotion Ω φ p q U V T := by
  have hs := hΩ.trans (closedBall_subset_closedBall (by linarith : R / 2 ≤ R))
  have he := h 1 one_pos
  refine ⟨⟨hl, ?_⟩, ⟨ht, hn, ?_, ?_⟩, ⟨by simpa using ht.neg,
    hn.mono fun _ hj => neg_ne_zero.mpr hj, ?_, ?_⟩, ?_, ?_⟩
  · intro K hc hk
    have hu : ∀ᶠ j in atTop, MapsTo (U j) K Ω :=
      eventual_interior ho hc hk ht (he.mono fun _ hj z hz =>
        hj.choose_spec.2.displacement z (hs (hk hz)))
    have hv : ∀ᶠ j in atTop, MapsTo (V j) K Ω :=
      eventual_interior ho hc hk ht (he.mono fun _ hj z hz =>
        hj.choose_spec.2.displacementRev z (hs (hk hz)))
    filter_upwards [hp, he, hu, hv] with j h₀ hj h₁ h₂
    obtain ⟨θ, _, ha⟩ := hj
    refine ⟨h₁, h₂, ?_, ?_⟩
    · intro z hz
      rw [← h₀.1 (h₁ hz), ← h₀.2 (hk hz), ha.forward z (hs (hk hz))]
    intro z hz
    rw [← h₀.2 (h₂ hz), ← h₀.1 (hk hz), ha.backward z (hs (hk hz))]
  · intro K _ hk
    exact he.mono fun _ hj => hj.choose_spec.2.analytic.mono (hk.trans hs)
  · intro K _ hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h (ε / 9) (by positivity)] with j hj z hz
    obtain ⟨θ, hθ, ha⟩ := hj
    rw [dist_comm, dist_eq_norm]
    exact (ha.relative z (hs (hk hz))).trans_lt (by linarith)
  · intro K _ hk
    exact he.mono fun _ hj => hj.choose_spec.2.analyticRev.mono (hk.trans hs)
  · intro K _ hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h (ε / 9) (by positivity)] with j hj z hz
    obtain ⟨θ, hθ, ha⟩ := hj
    rw [dist_comm, dist_eq_norm]
    exact (ha.relativeRev z (hs (hk hz))).trans_lt (by linarith)
  · intro K _ hk
    exact he.mono fun _ hj _ hz => hj.choose_spec.2.leftInv (hΩ (hk hz))
  · intro K _ hk
    exact he.mono fun _ hj _ hz => hj.choose_spec.2.rightInv (hΩ (hk hz))

end HolomorphicOverlaps
