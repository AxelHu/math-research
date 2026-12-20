import AnalyticOverlaps.FieldExtract

/-!
# Compact neighborhoods for synchronizing two motions

The bounds below control every integration step, not just the
endpoint of a repeated comparison.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

structure Buffer (Ω K L : Set ℂ) (f : ℂ → ℂ) (r M η : ℝ) : Prop where
  compact : IsCompact L
  inner : K ⊆ L
  outer : L ⊆ Ω
  radius : 0 < r
  positive : 0 < M
  bound : ∀ z ∈ L, ‖f z‖ + 1 ≤ M
  near : ∀ x ∈ K, ∀ y : ℂ, ‖y - x‖ ≤ r → y ∈ L ∧ ‖f y - f x‖ ≤ η

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K L : Set ℂ}
variable {ε η r M s : ℝ} {f A : ℂ → ℂ}

theorem Available.buffer (h : Available Ω φ f) (ho : IsOpen Ω)
    (hc : IsCompact K) (hk : K ⊆ Ω) (he : 0 < η) :
    ∃ (L : Set ℂ) (r M : ℝ), Buffer Ω K L f r M η := by
  obtain ⟨δ, hd, hs⟩ := hc.exists_cthickening_subset_open ho hk
  let L := cthickening δ K
  have hL : IsCompact L := hc.cthickening
  have hsub : K ⊆ L := self_subset_cthickening _
  have hcont : ContinuousOn f L := (h.analytic ho).continuousOn.mono hs
  obtain ⟨N, hn⟩ := hL.exists_bound_of_continuousOn hcont
  obtain ⟨u, hu, hv⟩ := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous hcont) η he
  refine ⟨L, min δ (u / 2), max N 0 + 1, hL, hsub, hs, by positivity, by positivity,
    fun z hz => add_le_add ((hn z hz).trans (le_max_left _ _)) le_rfl, ?_⟩
  intro x hx y hy
  have hdist : dist y x ≤ min δ (u / 2) := by rwa [dist_eq_norm]
  have hm : y ∈ L :=
    closedBall_subset_cthickening hx δ (mem_closedBall.mpr (hdist.trans (min_le_left _ _)))
  refine ⟨hm, ?_⟩
  rw [← dist_eq_norm]
  exact (hv y hm x (hsub hx)
    (hdist.trans_lt ((min_le_right _ _).trans_lt (by linarith)))).le

lemma Buffer.negative (h : Buffer Ω K L f r M η) : Buffer Ω K L (-f) r M η := by
  refine ⟨h.compact, h.inner, h.outer, h.radius, h.positive, ?_, ?_⟩
  · intro z hz
    simpa using h.bound z hz
  intro x hx y hy
  obtain ⟨hm, hd⟩ := h.near x hx y hy
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  exact ⟨hm, hd⟩

lemma Side.displacement (h : Side Ω φ L ε s f A) (hs : 0 < s)
    (hε : ε ≤ 1) (hb : Buffer Ω K L f r M η) {y : ℂ} (hy : y ∈ L) :
    ‖A y - y‖ ≤ s * M := by
  apply (norm_le_norm_sub_add (A y - y) ((s : ℂ) * f y)).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  apply (add_le_add (h.estimate _ hy) le_rfl).trans
  rw [mul_comm ε, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [hb.bound y hy]) hs.le

lemma Side.frozen (h : Side Ω φ L ε s f A) (hs : 0 < s)
    (hε : ε ≤ η) (hb : Buffer Ω K L f r M η)
    {x y : ℂ} (hx : x ∈ K) (hy : ‖y - x‖ ≤ r) :
    ‖A y - y - (s : ℂ) * f x‖ ≤ 2 * η * s := by
  obtain ⟨hm, hi⟩ := hb.near _ hx _ hy
  rw [show A y - y - (s : ℂ) * f x =
    A y - y - (s : ℂ) * f y + (s : ℂ) * (f y - f x) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact (add_le_add ((h.estimate _ hm).trans (mul_le_mul_of_nonneg_right hε hs.le))
    (mul_le_mul_of_nonneg_left hi hs.le)).trans (le_of_eq (by ring))

end AnalyticOverlaps.Field
