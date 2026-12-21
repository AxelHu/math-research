import BarrierFronts.Envelope
import Mathlib.Analysis.Calculus.Rademacher

/-!
# A slow transition with a quantitative margin

The speed of the exponential envelope controls a derivative almost
everywhere. This gives the negative margin required at the last
logarithmic scale even for errors tending to zero arbitrarily slowly.
-/

namespace BarrierFronts.Periodic.Control

open Real Filter Topology Set MeasureTheory

noncomputable section

variable (r : Control)

theorem envelope_drop {x y : ℝ} (hxy : x ≤ y) :
    r.envelope x - r.envelope y ≤ r.a * (y-x) := by
  have h₁ := (mul_le_mul_of_nonneg_right (add_one_le_exp (r.a*(x-y)))
    (r.envelope_nonneg x)).trans (r.envelope_lower hxy)
  have h₂ := mul_le_of_le_one_right (mul_nonneg r.speed.le (sub_nonneg.mpr hxy))
    ((r.envelope_bounds x).2.trans (sub_le_self _ r.start))
  linarith only [h₁,h₂]

theorem envelope_lipschitz : LipschitzWith ⟨r.a,r.speed.le⟩ r.envelope := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_mk]
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (r.envelope_antitone h)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact r.envelope_drop h
  · rw [abs_sub_comm (r.envelope x) (r.envelope y),
      abs_of_nonneg (sub_nonneg.mpr (r.envelope_antitone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact r.envelope_drop h

def transition (z : ℝ) := 1-r.envelope z

theorem transition_bounds (z : ℝ) :
    r.ε ≤ r.transition z ∧ r.transition z ≤ 1-r.γ z := by
  obtain ⟨h₁,h₂⟩ := r.envelope_bounds z
  unfold transition
  constructor <;> linarith

theorem initial {z : ℝ} (h : r.γ z = 1-r.ε) : r.transition z = r.ε := by
  have hm := r.transition_bounds z
  linarith

theorem transition_tendsto : Tendsto r.transition atTop (𝓝 1) := by
  simpa [transition] using
    (tendsto_const_nhds (x := (1:ℝ))).sub r.envelope_tendsto

theorem transition_speed :
    ∀ᵐ z ∂volume, ∃ d : ℝ, HasDerivAt r.transition d z ∧
      0 ≤ d ∧ d ≤ r.a * (1-r.transition z) := by
  have hae : ∀ᵐ z ∂volume, DifferentiableAt ℝ r.envelope z :=
    r.envelope_lipschitz.ae_differentiableAt
  filter_upwards [hae] with z hz
  have hd := hz.hasDerivAt
  refine ⟨_,hd.const_sub 1,neg_nonneg.mpr (hd.nonpos_of_antitone r.envelope_antitone),?_⟩
  have hw := (((hasDerivAt_id' z).const_mul r.a).exp.mul hd).nonneg_of_monotone
    r.scaled_mono
  apply le_of_mul_le_mul_left _ (exp_pos (r.a*z))
  unfold transition
  linarith only [hw]

/-- The terminal mixing argument applied to the actual feedback law.
The gap and its two endpoints may vary with time. -/
theorem slow_margin {u v p b : ℝ → ℝ}
    (hu : ∀ z, HasDerivAt u ((b z-p z*u z^2)/2) z)
    (hv : ∀ z, HasDerivAt v ((b z-p z*v z^2)/2) z)
    (hp : ∀ z, 0 ≤ p z) (hgap : ∀ z, u z ≤ v z)
    (ha : ∀ z, 4*r.a ≤ r.ε*p z*(v z-u z)) :
    ∀ᵐ z ∂volume,
      2 * deriv (mix u v r.transition) z + p z * mix u v r.transition z ^ 2 - b z ≤
        -(p z * r.ε * r.γ z * (v z-u z)^2)/2 := by
  filter_upwards [r.transition_speed] with z hz
  obtain ⟨d,hd,_,hs⟩ := hz
  obtain ⟨hl,hr⟩ := r.transition_bounds z
  have hg : r.γ z ≤ 1-r.transition z := by linarith
  have ht := (r.bound z).1.trans hg
  have hspeed : 4*d ≤ r.ε*p z*(v z-u z)*(1-r.transition z) := by
    linarith only [hs,mul_le_mul_of_nonneg_right (ha z) ht]
  refine (mix_margin (hu z) (hv z) hd (hp z) (hgap z) hl (by linarith) hspeed).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (mul_nonneg (hp z) r.start) (sq_nonneg (v z-u z)))
  linarith only [hmul]

end

end BarrierFronts.Periodic.Control
