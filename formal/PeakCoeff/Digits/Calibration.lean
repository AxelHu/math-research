import PeakCoeff.Digits.LockTest

/-! A bounded, piecewise affine correction. Opposite signs give a
supporting tangent plus a nonnegative term. Equal signs force either
a strictly larger angle or a transition from zero to π. -/

noncomputable section
namespace PeakDigits
open Real Set

def excess (s : ℕ) (η η' t u : ℝ) :=
  cos (contact s)*cos η - cos (t+η) + potential s η' u - potential s η t

variable {s : ℕ} (hs : 3≤s)
include hs

theorem flip_identity (η t u : ℝ) :
    excess s η (-η) t u = gap (contact s) η t + rising s η*(s*t+u-π) := by
  unfold excess gap potential rising jump
  rw [cos_add (contact s) η,sin_add (contact s) η,cos_neg,sin_neg,
    ←slope_eq s,←tilt_eq hs,←contact_eq s]
  ring

theorem same_identity (η t u : ℝ) :
    excess s η η t u = gap (contact s) η t + 2*jump s*sin η +
      rising s η*(s*t-u-π) + 2*slope s*cos η*u := by
  rw [show excess s η η t u = excess s η (-η) t u +
    2*(jump s-tilt s*u)*sin η by unfold excess potential; rw [cos_neg,sin_neg]; ring,
    flip_identity hs]
  unfold rising
  ring

theorem start_identity (η : ℝ) :
    excess s η η 0 π = gap (contact s) η 0 + 2*(jump s-π*tilt s)*sin η := by
  rw [same_identity hs]
  unfold rising
  ring

namespace Test
variable {η t u : ℝ} (h : Test s η)
include h

theorem flip_bound (ht : t∈Icc 0 π) (hk : π≤s*t+u) :
    0≤excess s η (-η) t u ∧
    (excess s η (-η) t u=0 → t=contact s ∧ u=contact s) := by
  rw [flip_identity hs]
  have hg := h.gap_nonneg hs ht
  have hr := mul_nonneg h.positive.le (sub_nonneg.mpr hk)
  refine ⟨add_nonneg hg hr,fun he => ?_⟩
  have h₁ := h.gap_eq hs ht (by linarith only [he,hg,hr])
  have h₂ : s*t+u-π=0 := (mul_eq_zero.mp
    (show rising s η*(s*t+u-π)=0 by linarith only [he,hg,hr])).resolve_left h.positive.ne'
  rw [h₁] at h₂
  exact ⟨h₁,by linarith only [h₂,contact_eq s]⟩

theorem same_strict (ht : t∈Icc 0 π) (hu : u∈Icc 0 π) (hk : π≤|s*t-u|) :
    0<excess s η η t u := by
  have hp : 0<(s:ℝ) := by linarith [real_base hs]
  rcases le_abs.mp hk with hl|hl
  · have hb : edge s≤t := by
      rw [edge,div_le_iff₀' hp]
      linarith only [hl,hu.1]
    rw [same_identity hs]
    have he := h.gap_after hs ⟨hb,ht.2⟩
    have h₁ := mul_nonneg h.positive.le (sub_nonneg.mpr hl)
    have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (slope_pos hs).le) (h.cos_pos hs).le) hu.1
    linarith only [he,h₁,h₂]
  · have he := mul_nonneg hp.le ht.1
    have h₁ : s*t=0 := by linarith only [he,hu.2,hl]
    have h₂ : u=π := by linarith only [he,hu.2,hl]
    rw [(mul_eq_zero.mp h₁).resolve_left hp.ne',h₂,start_identity hs]
    linarith only [h.start]

end Test
end PeakDigits
