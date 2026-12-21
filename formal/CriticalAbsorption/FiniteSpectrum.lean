import CriticalAbsorption.Tail

/-!
# An explicit finite-width lower bound

M is the variance of the rescaled step, B and R are truncated
third and fourth moments and L is the expected loss from marks.
-/

namespace CriticalAbsorption

open MeasureTheory Real Set

private theorem tilt_loss {a M B R L : ℝ} (hm : 0 < M)
    (hl : 0 ≤ L) (hl' : L ≤ M) (hr : 0 ≤ R)
    (hb : B^2 ≤ 4 * (a*M)^2 + 2 * (M / 1000000) * R) :
    320 * (B+L)^2 / M ≤ 2560 * a^2 * M + R/256 + 640 * L := by
  rw [div_le_iff₀ hm]
  nlinarith [sq_nonneg (B-L), mul_le_mul_of_nonneg_right hl' hl,
    mul_nonneg hm.le hr]

private theorem log_linear {v x M : ℝ} (h : -M ≤ v) (h' : v ≤ 0)
    (hm : M ≤ 1/2) (hx : 1 + v ≤ x) :
    0 < x ∧ v - 2*M^2 ≤ log x := by
  have hp : 0 < 1 + v := by linarith
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hlog
  refine ⟨hp.trans_le hx, le_trans ?_ (log_le_log hp hx)⟩
  have he : (1+v)⁻¹ ≤ 1 - v + 2*M^2 := by
    rw [← one_div, div_le_iff₀ hp]
    have hv : v^2 ≤ M^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1+v by linarith) (sq_nonneg M)]
  linarith

private theorem lower_from_cosine {a M B R L x : ℝ} (hm : 0 < M) (hm' : M ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1/256) (hl : 0 ≤ L) (hl' : L ≤ M / 1000000)
    (hr : 0 ≤ R) (hr' : R ≤ M)
    (hb : B^2 ≤ 4 * (a*M)^2 + 2 * (M/1000000) * R)
    (hx : 1 - M / 2 + R / 128 - L - 320 * (B + L)^2 / M ≤ x) :
    0 < x ∧ -M / 2 + R / 256 - 641 * L - 2560 * a^2 * M - 2*M^2 ≤ log x := by
  have hcost := tilt_loss hm hl (show L ≤ M by linarith) hr hb
  have ha2 : a^2 ≤ (1/256 : ℝ)^2 := pow_le_pow_left₀ ha ha' _
  have hpos := mul_nonneg (sq_nonneg a) hm.le
  apply log_linear _ _ hm'
  · linarith
  · linarith [mul_le_mul_of_nonneg_right ha2 hm.le]
  · linarith

namespace Step

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (S : Step μ)

/-- The tilt solves the integral equation, and the comparison
is for the actual killed one-step integral at every starting point. -/
theorem finite_spectral {a : ℝ} (hm : 0 < S.second) (hm' : S.second ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1/256) (ht : S.tail a ≤ S.second / 1000000)
    (hl : S.loss ≤ S.second / 1000000) :
    ∃ t rate : ℝ, |t| ≤ 1/4 ∧ |t| ≤ 16 * (S.third+S.loss) / S.second ∧
      S.sine t = 0 ∧ 0 < rate ∧
      -S.second / 2 + S.fourth / 256 - 641 * S.loss - 2560 * a^2 * S.second -
        2*S.second^2 ≤ log rate ∧
      ∀ y ∈ Icc (0 : ℝ) π, rate * wave t y ≤ S.transfer t y := by
  have hs : 64 * (S.third + S.loss) ≤ S.second := by
    linarith [S.third_small ha, mul_le_mul_of_nonneg_right ha' hm.le]
  obtain ⟨t, hb, hzero, hcos⟩ := S.finite_tilt hm hs
  have hsmall : |t| ≤ 1/4 :=
    hb.trans ((div_le_iff₀ hm).mpr (by linarith))
  have hg : S.fourth ≤ S.second :=
    integral_mono S.fourth_int S.sq (fun ω ↦ (fourthGain_bounds _).2)
  have hsq := S.third_sq ha (by positivity : 0 < S.second / 1000000) ht
  obtain ⟨hp, hlog⟩ := lower_from_cosine hm hm' ha ha' S.loss_nonneg hl
    S.fourth_nonneg hg hsq hcos
  exact ⟨t, S.cosine t, hsmall, hb, hzero, hp, hlog, fun _ hy ↦ S.transfer_lower hsmall hzero hy⟩

end Step

end CriticalAbsorption
