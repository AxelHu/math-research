import HolomorphicOverlaps.PlaneFour
import AnalyticOverlaps.FieldWordGap

/-!
# Localizing the observation set

Only the part of the invariant compactum in a tiny disk about the
linearizing anchor is needed. It is a uniqueness set for positive
words, even when it has zero area or no arc.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

structure Anchor {ι : Type*} (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) : Prop where
  compact : IsCompact K
  inside : K ⊆ Ω
  invariant : ∀ i, MapsTo (φ i) K K
  zero : 0 ∈ K

def patch (K : Set ℂ) (r : ℝ) := K ∩ closedBall (0 : ℂ) r

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ : ℂ} {r : ℝ}

lemma Anchor.compact_patch (h : Anchor Ω K φ) (r : ℝ) : IsCompact (patch K r) :=
  h.compact.inter_right isClosed_closedBall

lemma Anchor.zero_patch (h : Anchor Ω K φ) (hr : 0 < r) : 0 ∈ patch K r :=
  ⟨h.zero, mem_closedBall_self hr.le⟩

theorem Chart.patch_unique (h : Chart Ω φ f μ) (hk : Anchor Ω K φ) (hr : 0 < r)
    {P Q : ℂ → ℂ} (hp : AnalyticOnNhd ℂ P Ω) (hq : AnalyticOnNhd ℂ Q Ω)
    (he : EqOn P Q (patch K r)) : EqOn P Q Ω := by
  obtain ⟨i, hi⟩ := h.moved
  let x := fun n : ℕ => μ^n * φ i 0
  have ht : Tendsto x atTop (𝓝 (0 : ℂ)) := by
    simpa [x] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.shrink).mul_const (φ i 0)
  have hu : Tendsto x atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n =>
      mul_ne_zero (pow_ne_zero n h.nonzero) hi⟩
  apply hp.eqOn_of_preconnected_of_frequently_eq hq h.connected h.zero
  intro hn
  obtain ⟨n, hx, hv⟩ := ((hu.eventually hn).and
    (ht.eventually (closedBall_mem_nhds (0 : ℂ) hr))).exists
  obtain ⟨w, hw⟩ := h.iterated n
  have h₀ := hk.invariant i hk.zero
  have hm : x n ∈ K := by
    rw [show x n = word φ w (φ i 0) from (hw _ (hk.inside h₀)).symm]
    exact word_maps hk.invariant w h₀
  exact hx (he ⟨hm, hv⟩)

theorem Chart.fast_patch (h : Chart Ω φ f μ) (hk : Anchor Ω K φ) (hr : 0 < r)
    {p q : ℕ → List ι} {C : ℝ} {u : ℕ → ℝ} (hf : FastOn φ p q K C u) :
    FastOn φ p q (patch K r) C u := by
  refine ⟨hf.length, hf.constant, ?_, ?_, hf.logarithm⟩
  · filter_upwards [hf.distinct] with j hj he
    exact hj ((h.patch_unique hk hr (h.regular _).analytic (h.regular _).analytic he).mono hk.inside)
  exact hf.bound.mono fun _ hj z hz => hj z hz.1

lemma Chart.anchor_radius (h : Chart Ω φ f μ) :
    ∃ (r : ℝ) (i : ι), 0 < r ∧ closedBall 0 (64 * r) ⊆ Ω ∧
      ∀ z ∈ closedBall (0 : ℂ) r, 2 * r ≤ ‖φ i z‖ := by
  obtain ⟨i, hi⟩ := h.moved
  have hn := norm_pos_iff.mpr hi
  have hv := (h.letters i).analytic 0 h.zero
  have hu := hv.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hn))
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.domain.mem_nhds h.zero) hu)
  let r := min (s / 128) (‖φ i 0‖ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h₁ : r ≤ s / 128 := min_le_left _ _
  have h₂ : r ≤ ‖φ i 0‖ / 4 := min_le_right _ _
  refine ⟨r, i, hr, ?_, ?_⟩
  · exact fun z hz => (hsub (closedBall_subset_ball (by linarith : 64 * r < s) hz)).1
  intro z hz
  have h₃ : ‖φ i 0‖ / 2 < ‖φ i z‖ :=
    (hsub (closedBall_subset_ball (by linarith : r < s) hz)).2
  linarith

end HolomorphicOverlaps
