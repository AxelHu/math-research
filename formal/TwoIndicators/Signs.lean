import TwoIndicators.Deriv
import TwoIndicators.Stationary

/-! Link the calculus comparison to the derivative of the actual
two-path objective, including the strict signs on either side. -/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d R S s t : ℝ}

def ratioAt (p q c d t : ℝ) : ℝ :=
  ratio p q c d (t^q⁻¹) ((1-t)^q⁻¹)

theorem odds_strict (hq : 1 < q) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hst : s < t) :
    s^q⁻¹ / (1-s)^q⁻¹ < t^q⁻¹ / (1-t)^q⁻¹ := by
  have hq₀ : 0 < q := by linarith
  have h₁ := parameter_arc hq hs
  have h₂ := parameter_arc hq ht
  rw [div_lt_div_iff₀ h₁.2.1 h₂.2.1]
  have hx := Real.rpow_lt_rpow hs.1.le hst (inv_pos.mpr hq₀)
  have hy := Real.rpow_lt_rpow (sub_nonneg.mpr ht.2.le)
    (sub_lt_sub_left hst 1) (inv_pos.mpr hq₀)
  exact (mul_lt_mul_of_pos_right hx h₂.2.1).trans (mul_lt_mul_of_pos_left hy h₂.1)

theorem ratioAt_strict (hpq : p.HolderConjugate q) (w : Arc p c d) :
    StrictAntiOn (ratioAt p q c d) (Ioo 0 1) := by
  intro s hs t ht hst
  exact ratio_decreases hpq w (parameter_arc hpq.symm.lt hs)
    (parameter_arc hpq.symm.lt ht) (odds_strict hpq.symm.lt hs ht hst)

theorem gaps (hpq : p.HolderConjugate q) (w : Arc p c d) (h : Arc q R S) :
    0 < vertical p c d R S ∧
      arcChord q (lower p c d R S) (upper p c d R S) =
        horizontal p c d R S / vertical p c d R S := by
  have hx₁ := mul_pos w.1 h.1
  have hx₂ := mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt))
  have hy₁ := mul_pos w.1 (sub_pos.mpr (h.left_lt hpq.symm.lt))
  have hy₂ := mul_pos w.2.1 h.2.1
  have hx := face_arc hpq hx₁ hx₂
  have hy := face_arc hpq hy₁ hy₂
  have hs₁ : face p (d*(1-S)) (c*R) / face p (c*R) (d*(1-S)) =
      lower p c d R S := face_slope p hx₁ hx₂
  have hs₂ : face p (d*S) (c*(1-R)) / face p (c*(1-R)) (d*S) =
      upper p c d R S := face_slope p hy₁ hy₂
  obtain ⟨ha,hab⟩ := endpoints hpq w h
  have hv := chord_den_pos hpq.symm.lt ha hab
  rw [← hs₁,← hs₂,hx.radius_eq hpq.symm.pos,hy.radius_eq hpq.symm.pos,
    div_mul_cancel₀ _ hx.1.ne',div_mul_cancel₀ _ hy.1.ne'] at hv
  refine ⟨hv,?_⟩
  rw [arcChord,← hs₁,← hs₂,hx.radius_eq hpq.symm.pos,hy.radius_eq hpq.symm.pos,
    div_mul_cancel₀ _ hx.1.ne',div_mul_cancel₀ _ hy.1.ne']
  rfl

theorem delta_factor (hpq : p.HolderConjugate q) (w : Arc p c d) (h : Arc q R S) :
    ∃ k : ℝ, 0 < k ∧ delta p q c d R S = k * (ratio p q c d R S - d/c) := by
  obtain ⟨hv,he⟩ := gaps hpq w h
  have hc := w.1
  have hq := hpq.symm.pos
  have hR := Real.rpow_pos_of_pos h.1 (q-1)
  have hS := Real.rpow_pos_of_pos h.2.1 (q-1)
  refine ⟨c * vertical p c d R S / (q*S^(q-1)),by positivity,?_⟩
  rw [delta,ratio,he,Real.div_rpow h.1.le h.2.1.le]
  field_simp

theorem slope_sign (hpq : p.HolderConjugate q) (w : Arc p c d) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (profileAt p q c d)
      (k * (ratioAt p q c d t - d/c)) t := by
  obtain ⟨k,hk,h⟩ := delta_factor hpq w (parameter_arc hpq.symm.lt ht)
  refine ⟨k,hk,?_⟩
  rw [ratioAt,← h]
  exact profile_deriv hpq w ht

end TwoIndicators
