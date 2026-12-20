import AnalyticOverlaps.FieldAnnulus
import AnalyticOverlaps.FieldFlow

/-!
# Transferring a fast sequence from a segment

The comparison domain can be much larger than the observation
segment. Only its initial subsegment near zero is needed.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {b : ℂ} {Ω : Set ℂ} {κ R : ℝ}

structure FastSegment (φ : ι → ℂ → ℂ) (p q : ℕ → List ι) (b : ℂ) : Prop where
  grows : Tendsto (fun j => (p j).length) atTop atTop
  fast : ∀ c : ℝ, 0 < c → c < 1 →
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖word φ (q j) (b * (t : ℂ)) - word φ (p j) (b * (t : ℂ))‖ ≤ c ^ (p j).length

lemma FastSegment.shrink (h : FastSegment φ p q b) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) : FastSegment φ p q (b * (s : ℂ)) := by
  refine ⟨h.grows, ?_⟩
  intro c hc hc'
  filter_upwards [h.fast c hc hc'] with j hj t ht
  rw [mul_assoc, ← Complex.ofReal_mul]
  exact hj (s * t) ⟨mul_nonneg hs.le ht.1,
    (mul_le_of_le_one_left ht.1 hs').trans ht.2⟩

lemma FastSegment.localize (h : FastSegment φ p q b) (hb : b ≠ 0)
    (ho : IsOpen Ω) (h₀ : (0 : ℂ) ∈ Ω) :
    ∃ a : ℂ, a ≠ 0 ∧ closedBall (0 : ℂ) (5 * ‖a‖) ⊆ Ω ∧ FastSegment φ p q a := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h₀)
  have hp := norm_pos_iff.mpr hb
  let s := min 1 (r / (10 * ‖b‖))
  have hsp : 0 < s := by unfold s; positivity
  have hsb : s * (10 * ‖b‖) ≤ r :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨b * (s : ℂ), mul_ne_zero hb (by exact_mod_cast hsp.ne'), ?_,
    h.shrink hsp (min_le_left _ _)⟩
  apply Subset.trans _ hs
  apply closedBall_subset_ball
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp]
  linarith

theorem FastSegment.propagate (h : FastSegment φ p q b) (hb : b ≠ 0)
    (ho : IsOpen Ω) (h₀ : (0 : ℂ) ∈ Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) :
    ∃ (S : ℝ) (δ : ℕ → ℝ), 0 < S ∧ closedBall (0 : ℂ) S ⊆ Ω ∧
      Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ j : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
        ‖word φ (q j) z - word φ (p j) z‖ ≤ κ ^ (p j).length * δ j := by
  obtain ⟨a, ha, hsub, hfast⟩ := h.localize hb ho h₀
  have hp := norm_pos_iff.mpr ha
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds hκ))).exists
  let u := (1 / 2 : ℝ) ^ k / κ
  let M := 2 * R + 1
  have hM : 1 ≤ M := by unfold M; linarith
  have hsmall : u < 1 := (div_lt_one hκ).mpr hk'
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ u by unfold u; positivity) hsmall).comp hfast.grows
  refine ⟨‖a‖, fun j => M * u ^ (p j).length, hp,
    (closedBall_subset_closedBall (by linarith)).trans hsub, ?_, ?_⟩
  · simpa only [Function.comp_def, mul_zero] using hd.const_mul M
  have hpos : 1 < (16 : ℝ) ^ k := one_lt_pow₀ (by norm_num) hk.ne'
  filter_upwards [hfast.fast (1 / 16 ^ k) (by positivity) ((div_lt_one (by positivity)).mpr hpos)]
    with j hj z hz
  let F := fun x => word φ (q j) x - word φ (p j) x
  have hq := branch_word hφ (q j)
  have hP := branch_word hφ (p j)
  have hA : AnalyticOnNhd ℂ F (closedBall 0 (5 * ‖a‖)) :=
    (hq.analytic.sub hP.analytic).mono hsub
  have hout (x : ℂ) (hx : x ∈ closedBall 0 (5 * ‖a‖)) : ‖F x‖ ≤ M := by
    apply (norm_sub_le _ _).trans
    unfold M
    linarith [mem_closedBall_zero_iff.mp (hΩ (hq.maps (hsub hx))),
      mem_closedBall_zero_iff.mp (hΩ (hP.maps (hsub hx)))]
  have hin (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) :
      ‖F (a * (t : ℂ))‖ ≤ M / 16 ^ (k * (p j).length) := by
    apply (hj t ht').trans
    rw [pow_mul, div_pow, one_pow]
    exact div_le_div_of_nonneg_right hM (by positivity)
  apply (segment_to_disk ha (zero_le_one.trans hM) hA hout hin z hz).trans
  unfold u
  rw [pow_mul, div_pow ((1 / 2 : ℝ) ^ k) κ]
  exact le_of_eq (by field_simp)

end AnalyticOverlaps.Field
