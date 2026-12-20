import HolomorphicOverlaps.PlaneDerivative

/-!
# The maximum after restriction to the anchor disk

The observation can be much smaller than the global gap. Its own
logarithm gives the zero-count budget and the word-length budget.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

def gap {ι : Type*} (φ : ι → ℂ → ℂ) (M : ℝ) (p q : List ι) (z : ℂ) :=
  (word φ q z - word φ p z) / ((2 * M : ℝ) : ℂ)

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ : ℂ} {r M σ d C : ℝ} {v : Bool → List ι}
  {p q : ℕ → List ι} {u : ℕ → ℝ}

lemma gap_norm (φ : ι → ℂ → ℂ) (hM : 1 ≤ M) (p q : List ι) (z : ℂ) :
    ‖gap φ M p q z‖ = ‖word φ q z - word φ p z‖ / (2 * M) := by
  rw [gap, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * M)]

lemma Selection.disk (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hM : 1 ≤ M) (hb : Ω ⊆ closedBall 0 M) (p q : List ι) :
    DiskBound (gap φ M p q) r := by
  have ha : AnalyticOnNhd ℂ (gap φ M p q) Ω :=
    ((h.regular q).analytic.sub (h.regular p).analytic).div_const
  refine ⟨s.radius, (ha.mono s.sub).differentiableOn, ?_⟩
  intro z hz
  rw [gap_norm _ hM, div_le_iff₀ (by linarith : 0 < 2 * M)]
  have hm (w : List ι) := mem_closedBall_zero_iff.mp (hb ((h.regular w).maps (s.sub hz)))
  linarith [norm_sub_le (word φ q z) (word φ p z), hm p, hm q]

lemma Selection.observed (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hk : Anchor Ω K φ) (hM : 1 ≤ M) (hb : Ω ⊆ closedBall 0 M)
    (hf : FastOn φ p q K C u) :
    ∃ x, Observes (fun j => gap φ M (p j) (q j)) x (patch K r) := by
  have hmax (j : ℕ) : ∃ x ∈ patch K r, ∀ y ∈ patch K r,
      ‖gap φ M (p j) (q j) y‖ ≤ ‖gap φ M (p j) (q j) x‖ := by
    have hs : patch K r ⊆ closedBall 0 (32 * r) :=
      inter_subset_right.trans (closedBall_subset_closedBall (by linarith [s.radius]))
    obtain ⟨x, hx, hm⟩ := (hk.compact_patch r).exists_isMaxOn ⟨0, hk.zero_patch s.radius⟩
      (((s.disk h hM hb (p j) (q j)).diff.continuousOn.mono hs).norm)
    exact ⟨x, hx, fun _ hy => hm hy⟩
  choose x hx hm using hmax
  refine ⟨x, ?_, ?_⟩
  · filter_upwards [(h.fast_patch hk s.radius hf).distinct] with j hj
    refine ⟨hx j, ?_, hm j⟩
    by_contra! hle
    apply hj
    intro z hz
    have hh : ‖gap φ M (p j) (q j) z‖ ≤ 0 := (hm j z hz).trans hle
    rw [gap_norm _ hM, div_le_iff₀ (by linarith : 0 < 2 * M), zero_mul] at hh
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.bound, hf.vanishes hε] with j hbound hsmall
  rw [dist_zero_right, observation, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), gap_norm _ hM]
  exact (div_le_self (norm_nonneg _) (by linarith : 1 ≤ 2 * M)).trans_lt
    ((hbound _ (hx j).1).trans_lt hsmall)

lemma observed_fast (hM : 1 ≤ M) (hf : FastOn φ p q K C u)
    {x : ℕ → ℂ} (hx : Observes (fun j => gap φ M (p j) (q j)) x (patch K r))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j in atTop, observation (fun j => gap φ M (p j) (q j)) x j ≤ a ^ (p j).length := by
  filter_upwards [hf.bound, hf.geometric ha, hx.maximum] with j hb hg hm
  rw [observation, gap_norm _ hM]
  exact (div_le_self (norm_nonneg _) (by linarith : 1 ≤ 2 * M)).trans
    ((hb _ hm.1.1).trans hg)

end HolomorphicOverlaps
