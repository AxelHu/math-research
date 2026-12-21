import LocalPollard.PeriodicScoreFixed
import LocalPollard.PeriodicScorePrimitive

/-! Algebraic transition formulas for a clipped quadratic and its marginal.
They identify the first variation directly with differences of primitives. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- Clipped marginal in the first coordinate. -/
def marginal (p q a : ℝ) : ℝ :=
  max (max (q+a-1) 0) (min (min q a) ((p+q+a-1)/2))

def tent (θ x : ℝ) : ℝ := min x θ - θ*x

def gain (θ p q a : ℝ) : ℝ :=
  tent θ p * marginal p q a + θ*arcCost p q a - arcCost (min p θ) q a

private def clip (x d m : ℝ) : ℝ :=
  max 0 (min x (min m ((x+d)/2)))

private theorem clip_expansion {x d m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hd : d ≤ m) :
    clip x d m * (x+d-clip x d m) =
      max d 0 * x + ((max (x-|d|) 0)^2-(max (x-(2*m-d)) 0)^2)/4 ∧
    max (max d 0) (min m ((x+d)/2)) =
      max d 0 + (max (x-|d|) 0 - max (x-(2*m-d)) 0)/2 := by
  have hu : |d| ≤ 2*m-d := abs_le.mpr ⟨by linarith only [hm], by linarith only [hd]⟩
  unfold clip
  rcases le_total x |d| with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (h.trans hu))]
    rcases le_total 0 d with hd0|hd0
    · rw [abs_of_nonneg hd0] at h
      have ht : x ≤ (x+d)/2 := by linarith only [h]
      have htd : min m ((x+d)/2) ≤ d := min_le_of_right_le (by linarith only [h])
      rw [min_eq_left (le_min (h.trans hd) ht), max_eq_right hx,
        max_eq_left hd0, max_eq_left htd]
      constructor <;> ring
    · rw [abs_of_nonpos hd0] at h
      have ht : (x+d)/2 ≤ 0 := by linarith only [h]
      rw [min_eq_right (ht.trans hm), min_eq_right (ht.trans hx),
        max_eq_left ht, max_eq_right hd0, max_eq_left ht]
      constructor <;> ring
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total x (2*m-d) with hk|hk
  · have h0 : 0 ≤ (x+d)/2 := by linarith only [h,neg_le_abs d]
    have ht : (x+d)/2 ≤ x := by linarith only [h,le_abs_self d]
    have hl : max d 0 ≤ (x+d)/2 := max_le (by linarith only [ht]) h0
    rw [max_eq_right (sub_nonpos.mpr hk),
      min_eq_right (by linarith only [hk] : (x+d)/2 ≤ m),
      min_eq_right ht, max_eq_right h0, max_eq_right hl]
    rcases le_total 0 d with hd0|hd0
    · rw [abs_of_nonneg hd0, max_eq_left hd0]
      constructor <;> ring
    · rw [abs_of_nonpos hd0, max_eq_right hd0]
      constructor <;> ring
  have hmx : m ≤ x := by linarith only [hk,hd]
  rw [max_eq_left (sub_nonneg.mpr hk), min_eq_left (by linarith only [hk] : m ≤ (x+d)/2),
    min_eq_right hmx, max_eq_right hm, max_eq_right (max_le hd hm)]
  rcases le_total 0 d with hd0|hd0
  · rw [abs_of_nonneg hd0, max_eq_left hd0]
    constructor <;> ring
  · rw [abs_of_nonpos hd0, max_eq_right hd0]
    constructor <;> ring

theorem clipped_expansion {p q a : ℝ} (hp : 0 ≤ p) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    arcCost p q a = max (q+a-1) 0 * p +
      ((max (p-|q+a-1|) 0)^2 - (max (p-(1-|q-a|)) 0)^2)/4 ∧
    marginal p q a = max (q+a-1) 0 +
      (max (p-|q+a-1|) 0 - max (p-(1-|q-a|)) 0)/2 := by
  have h := clip_expansion hp (le_min hq.1 ha.1)
    (show q+a-1 ≤ min q a from le_min (by linarith only [ha.2]) (by linarith only [hq.2]))
  have hu : 2*min q a - (q+a-1) = 1-|q-a| := by
    rcases le_total q a with hqa|hqa
    · rw [min_eq_left hqa, abs_of_nonpos (sub_nonpos.mpr hqa)]
      ring
    · rw [min_eq_right hqa, abs_of_nonneg (sub_nonneg.mpr hqa)]
      ring
  rw [hu] at h
  unfold arcCost marginal
  rw [show p+q+a-1 = p+(q+a-1) by ring, min_assoc p q, ← min_assoc q a]
  exact h

private theorem ramp_primitive (θ x l : ℝ) :
    2*tent θ x*max (x-l) 0 + θ*(max (x-l) 0)^2 - (max (min x θ-l) 0)^2 =
      2*(primitive θ x - primitive θ (min x l)) := by
  rcases le_total x l with hx|hx
  · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx),
      max_eq_right (sub_nonpos.mpr ((min_le_left x θ).trans hx))]
    ring
  rw [min_eq_right hx, max_eq_left (sub_nonneg.mpr hx), tent]
  rcases le_total x θ with ht|ht
  · rw [min_eq_left ht, max_eq_left (sub_nonneg.mpr hx),
      primitive_left ht, primitive_left (hx.trans ht)]
    ring
  rw [min_eq_right ht, primitive_right ht]
  rcases le_total θ l with hl|hl
  · rw [max_eq_right (sub_nonpos.mpr hl), primitive_right hl]
    ring
  rw [max_eq_left (sub_nonneg.mpr hl), primitive_left hl]
  ring

/-- This bypasses differentiation at every face of the parameter cube. -/
theorem gain_primitive {θ p q a : ℝ} (hθ : 0 ≤ θ) (hp : 0 ≤ p)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    2*gain θ p q a = primitive θ (min p (1-|q-a|)) - primitive θ (min p |q+a-1|) := by
  obtain ⟨hc,hm⟩ := clipped_expansion hp hq ha
  rw [gain, hm, hc, (clipped_expansion (le_min hp hθ) hq ha).1]
  have hl := ramp_primitive θ p |q+a-1|
  have hu := ramp_primitive θ p (1-|q-a|)
  unfold tent at *
  linarith only [hl,hu]

end LocalPollard.PeriodicScore
