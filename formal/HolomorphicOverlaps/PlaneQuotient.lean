import HolomorphicOverlaps.PlaneProfiles

/-!
# Exact two-sided quotients of the profiled positive words

No real-symmetry hypothesis and no lower bound on the tiny translation
parameter are needed. The words may be extended outside the original
domain by unrelated formulae as long as each profile is analytic there.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Metric Topology

def quotient (P Q : MapSeq) (d : ℕ → ℂ) (R : ℝ) : MapSeq :=
  fun j => compareOn (normalize (P j) (d j)) (normalize (Q j) (d j)) R

variable {ι : Type*} {Ω O : Set ℂ} {P Q : MapSeq} {d δ : ℕ → ℂ} {R : ℝ}
  {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}

lemma Profiles.pairs (h : Profiles O P Q d δ) (hr : 0 < R)
    (hk : closedBall 0 (2 * R) ⊆ O) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ θ < ε, InversePair (P j) (Q j)
      (quotient P Q d R j) (quotient Q P d R j) R θ (δ j / d j) := by
  let θ := min (ε / 2) (1 / 8)
  have ht : 0 < θ := lt_min (by positivity) (by positivity)
  have ht' : θ ≤ 1 / 8 := min_le_right _ _
  have hp := Profiles.disk_chart (h.analytic.mono fun _ hj => hj.1) h.slope hr hk ht ht'
  have hq := Profiles.disk_chart (h.analytic.mono fun _ hj => hj.2) h.other_slope hr hk ht ht'
  have htiny : ∀ᶠ j in atTop, ‖δ j / d j‖ < R / 8 :=
    (Metric.tendsto_nhds.mp h.small (R / 8) (by positivity)).mono fun _ hdist =>
      by rwa [dist_zero_right] at hdist
  filter_upwards [hp, hq, h.nonzero, htiny, Metric.tendstoUniformlyOn_iff.mp
    (h.gap _ (isCompact_closedBall _ _) hk) θ ht] with j hf hg hn hs hgap
  have hτ := div_ne_zero hn.2 hn.1
  have heq (z : ℂ) (hz : z ∈ closedBall 0 R) :
      ‖normalize (Q j) (d j) z - normalize (P j) (d j) z - δ j / d j‖ ≤
        θ * ‖δ j / d j‖ := by
    have hv := hgap z (hf.enlarge hz)
    rw [dist_comm, dist_eq_norm] at hv
    have hdiff : normalize (Q j) (d j) z - normalize (P j) (d j) z - δ j / d j =
        ((Q j z - P j z) / δ j - 1) * (δ j / d j) := by
      unfold AnalyticOverlaps.Field.normalize
      field_simp [hn.1, hn.2]
    rw [hdiff, norm_mul]
    exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
  obtain ⟨hu, hv⟩ := hf.both hg hs.le heq
  refine ⟨θ, (min_le_left _ _).trans_lt (half_lt_self he), hu.analytic, hv.analytic,
    hu.inside, hv.inside, ?_, ?_, ?_, ?_, hu.displacement, ?_, hu.inverse hv hg hs.le,
    hv.inverse (by simpa using hu) hf (by simpa using hs.le)⟩
  · exact fun z hz => (div_left_inj' hn.1).mp (hu.equation z hz)
  · exact fun z hz => (div_left_inj' hn.1).mp (hv.equation z hz)
  · exact fun _ hz => (hu.relative hτ hz).trans (by linarith)
  · exact fun _ hz => (hv.relative (neg_ne_zero.mpr hτ) hz).trans (by linarith)
  · intro z hz
    simpa using hv.displacement z hz

theorem Profiles.motion (h : Profiles O P Q d δ) (hr : 0 < R)
    (hk : closedBall 0 (2 * R) ⊆ O) (ho : IsOpen Ω) (hΩ : Ω ⊆ closedBall 0 (R / 2))
    (hl : ∀ j, (p j).length = (q j).length)
    (hp : ∀ᶠ j in atTop, EqOn (P j) (word φ (p j)) Ω ∧ EqOn (Q j) (word φ (q j)) Ω) :
    ComplexMotion Ω φ p q (quotient P Q d R) (quotient Q P d R) (fun j => δ j / d j) :=
  complex_motion_of_pairs ho hr hΩ hl hp h.small
    (h.nonzero.mono fun _ hj => div_ne_zero hj.2 hj.1) (h.pairs hr hk)

end HolomorphicOverlaps
