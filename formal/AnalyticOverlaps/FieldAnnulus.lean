import AnalyticOverlaps.FieldJoukowski

/-!
# Propagation from one line segment to a complex disk

A monomial weight in the annulus makes the boundary bounds match.
The exponent is integral and there is no need to choose a logarithm.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric

lemma ringSet_closed : IsClosed ringSet :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

lemma boundary_ringSet {w : ℂ} (h : w ∈ frontier ringSet) : ‖w‖ = 1 ∨ ‖w‖ = 16 := by
  have hm : w ∈ ringSet := ringSet_closed.closure_eq ▸ h.1
  by_contra! hne
  have hl := lt_of_le_of_ne hm.1 hne.1.symm
  have hu := lt_of_le_of_ne hm.2 hne.2
  have ho : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 16} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 16} ⊆ ringSet :=
    fun _ hz => ⟨hz.1.le, hz.2.le⟩
  exact h.2 (interior_maximal hs ho ⟨hl, hu⟩)

theorem annulus_weight {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F ringSet)
    {M : ℝ} {n : ℕ} (h₁ : ∀ w : ℂ, ‖w‖ = 1 → ‖F w‖ ≤ M / 16 ^ n)
    (h₂ : ∀ w : ℂ, ‖w‖ = 16 → ‖F w‖ ≤ M)
    {w : ℂ} (hw : w ∈ ringSet) :
    ‖F w‖ ≤ M * (‖w‖ / 16) ^ n := by
  let G := fun z => F z / z ^ n
  have hg : AnalyticOnNhd ℂ G ringSet := by
    intro z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz.1)
    exact (hF z hz).div (analyticAt_id.pow _) (pow_ne_zero _ hn)
  have hs : Bornology.IsBounded ringSet :=
    isBounded_closedBall.subset (show ringSet ⊆ closedBall (0 : ℂ) 16 from
      fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have he : ∀ z ∈ frontier ringSet, ‖G z‖ ≤ M / 16 ^ n := by
    intro z hz
    rw [show G z = F z / z ^ n from rfl, norm_div, norm_pow]
    rcases boundary_ringSet hz with h | h
    · rw [h, one_pow, div_one]
      exact h₁ _ h
    · rw [h]
      exact div_le_div_of_nonneg_right (h₂ _ h) (by positivity)
  have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le hs
    (ringSet_closed.diffContOnCl_iff.mpr hg.differentiableOn) he (subset_closure hw)
  have hp := zero_lt_one.trans_le hw.1
  rw [show G w = F w / w ^ n from rfl, norm_div, norm_pow,
    div_le_iff₀ (pow_pos hp n)] at hbound
  rw [div_pow]
  exact hbound.trans (le_of_eq (by ring))

/-- If F has bound M on the disk of radius 5‖b‖ and bound
M/16^n on the segment [0,b], then F has bound M/2^n on the
closed disk of radius ‖b‖. The segment may have any direction. -/
theorem segment_to_disk {F : ℂ → ℂ} {b : ℂ} {M : ℝ} {n : ℕ}
    (hb : b ≠ 0) (hM : 0 ≤ M)
    (ha : AnalyticOnNhd ℂ F (closedBall 0 (5 * ‖b‖)))
    (hout : ∀ z ∈ closedBall (0 : ℂ) (5 * ‖b‖), ‖F z‖ ≤ M)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (b * (t : ℂ))‖ ≤ M / 16 ^ n) :
    ∀ z ∈ closedBall (0 : ℂ) ‖b‖, ‖F z‖ ≤ M * (1 / 2) ^ n := by
  have hJ : MapsTo (jouk b) ringSet (closedBall 0 (5 * ‖b‖)) := fun _ hw => jouk_image b hw
  have hj := ha.comp (jouk_analytic b) hJ
  have h₁ (w : ℂ) (hw : ‖w‖ = 1) : ‖(F ∘ jouk b) w‖ ≤ M / 16 ^ n := by
    obtain ⟨t, ht, heq⟩ := jouk_circle b hw
    rw [Function.comp_apply, heq]
    exact hin t ht
  have h₂ (w : ℂ) (hw : ‖w‖ = 16) : ‖(F ∘ jouk b) w‖ ≤ M :=
    hout _ (hJ (show w ∈ ringSet from ⟨by linarith, hw.le⟩))
  intro z hz
  obtain ⟨w, hw, hsmall, rfl⟩ := jouk_covers hb hz
  exact (annulus_weight hj h₁ h₂ hw).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) n) hM)

end AnalyticOverlaps.Field
