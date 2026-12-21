import BarrierPhase.Geometry

/-!
# An exponential correction for bounded steps

The clipped profile dominates its signed extension through any
one-step overshoot. Its square, after weighting, has an exponential
envelope. The same exponent enters the strict gain under averaging.
-/

namespace BarrierPhase

open Real

noncomputable section

def raw (w A b x : ℝ) := profile w A x - b*(1-exp (-x/2))

def clipped (w A b x : ℝ) :=
  if 0 ≤ x ∧ x ≤ w then max (raw w A b x) 0 else 0

theorem clipped_nonneg (w A b x : ℝ) : 0 ≤ clipped w A b x := by
  unfold clipped
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem clipped_pos {w A b x : ℝ} (h : 0 < clipped w A b x) :
    0 ≤ x ∧ x ≤ w ∧ clipped w A b x = raw w A b x := by
  unfold clipped at h ⊢
  split at h
  · rename_i hx
    rw [if_pos hx]
    exact ⟨hx.1,hx.2,max_eq_left ((lt_max_iff.mp h).resolve_right (lt_irrefl _)).le⟩
  · exact False.elim (lt_irrefl _ h)

private theorem before_correction {x b B : ℝ} (h : -B ≤ x) (h' : x ≤ 0)
    (hb : 0 ≤ b) (he : b*exp (B/2) ≤ 1) : x ≤ b*(1-exp (-x/2)) := by
  have hx : b*exp (-x/2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hb).trans he
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (x/2))
    (show 0 ≤ b*exp (-x/2) by positivity)
  rw [mul_assoc b _ (exp (x/2)),← exp_add,show -x/2+x/2=0 by ring,exp_zero] at h₁
  linarith [mul_le_mul_of_nonpos_right hx h']

theorem clip_dominates {w A b x B : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hb : 0 ≤ b) (he : b*exp (B/2) ≤ 1) (hw' : 2*B ≤ w)
    (hx : -B ≤ x) (hx' : x ≤ w+B) :
    raw w A b x ≤ clipped w A b x := by
  unfold clipped
  split
  · exact le_max_left _ _
  · rename_i h
    rw [raw,sub_nonpos]
    rcases le_total x 0 with h₁|h₁
    · exact (profile_before hw ha (by linarith) h₁).trans (before_correction hx h₁ hb he)
    · have h₂ : w ≤ x := le_of_not_ge (fun h₂ ↦ h ⟨h₁,h₂⟩)
      exact (profile_after hw ha h₂ (by linarith)).trans
        (mul_nonneg hb (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))))

theorem clip_lower {w A b x : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hx' : x ≤ w) :
    min x (w-x) - b ≤ clipped w A b x := by
  rw [clipped,if_pos ⟨hx,hx'⟩]
  apply le_trans _ (le_max_left _ _)
  unfold raw
  linarith [(interval_profile hw ha hx hx').1,mul_nonneg hb (exp_pos (-x/2)).le]

private theorem clip_envelope {w A b x : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hb : 0 ≤ b) (h : 0 < clipped w A b x) :
    clipped w A b x ≤ 32*exp (x/4) := by
  obtain ⟨hx,hx',he⟩ := clipped_pos h
  rw [he,raw]
  have hd := mul_nonneg hb (sub_nonneg.mpr
    (exp_le_one_iff.mpr (show -x/2 ≤ 0 by linarith)))
  linarith [(interval_profile hw ha hx hx').2,min_le_left x (w-x),add_one_le_exp (x/4)]

theorem clip_bound {w A b : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hb : 0 ≤ b) (x : ℝ) : exp (-x)*clipped w A b x ≤ 32 := by
  rcases (clipped_nonneg w A b x).eq_or_lt with h|h
  · rw [← h,mul_zero]
    norm_num
  · have hx := (clipped_pos h).1
    calc
      _ ≤ exp (-x)*(32*exp (x/4)) := by
        exact mul_le_mul_of_nonneg_left (clip_envelope hw ha hb h) (exp_pos _).le
      _ = 32*exp (-x+x/4) := by rw [exp_add]; ring
      _ ≤ 32 := mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))

theorem clip_square {w A b : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hb : 0 ≤ b) (x : ℝ) : exp (-x)*clipped w A b x^2 ≤ 1024*exp (-x/2) := by
  rcases (clipped_nonneg w A b x).eq_or_lt with h|h
  · rw [← h]
    rw [sq,zero_mul,mul_zero]
    positivity
  · calc
      _ ≤ exp (-x)*(32*exp (x/4))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le
          (clip_envelope hw ha hb h) 2) (exp_pos _).le
      _ = _ := by
        rw [show -x/2 = -x+(x/4+x/4) by ring,exp_add,exp_add]
        ring

end

end BarrierPhase
