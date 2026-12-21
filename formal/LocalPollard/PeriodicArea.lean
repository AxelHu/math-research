import LocalPollard.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The area of the part of a rectangle below a line of slope minus one. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.Arc

variable {p q a : ℝ}

def gate (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem gate_profile (t : ℝ) : Profile (gate t) where
  meas := Measurable.ite measurableSet_Iic measurable_const measurable_const
  nn x := by unfold gate; split <;> simp
  top x := by unfold gate; split <;> simp

def slice (q t x : ℝ) : ℝ := max (t-x) 0 - max (t-q-x) 0

theorem slice_continuous (q t : ℝ) : Continuous (slice q t) := by
  unfold slice
  fun_prop

theorem gate_integral (hq : 0 ≤ q) (t x : ℝ) :
    (∫ y in (0 : ℝ)..q, gate t (x+y)) = slice q t x := by
  have hg : (fun y => gate t (x+y)) = (Iic (t-x)).indicator (fun _ => (1 : ℝ)) := by
    funext y
    simp only [gate, Set.indicator, mem_Iic, le_sub_iff_add_le', add_comm x]
  change (∫ y in (0 : ℝ)..q, (fun z => gate t (x+z)) y) = _
  rw [hg, intervalIntegral.integral_of_le hq, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
    sub_zero, slice]
  rcases le_total q (t-x) with h | h
  · rw [min_eq_left h, max_eq_left hq, max_eq_left (hq.trans h),
      max_eq_left (show 0 ≤ t-q-x by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (show t-q-x ≤ 0 by linarith), sub_zero]

private theorem positive_prim (b : ℝ) :
    (∫ z in (0 : ℝ)..b, max z 0) = (max b 0)^2/2 := by
  rcases le_total 0 b with hb | hb
  · have hi : (∫ z in (0 : ℝ)..b, max z 0) = ∫ z in (0 : ℝ)..b, z := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb]
      exact fun {z} hz => max_eq_left hz.1
    rw [hi, integral_id, max_eq_left hb]
    ring
  · have hi : (∫ z in (0 : ℝ)..b, max z 0) = ∫ _z in (0 : ℝ)..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge hb]
      exact fun {z} hz => max_eq_right hz.2
    simp [hi, max_eq_right hb]

private theorem positive_integral (p t : ℝ) :
    (∫ x in (0 : ℝ)..p, max (t-x) 0) = ((max t 0)^2 - (max (t-p) 0)^2)/2 := by
  have hc : Continuous (fun z : ℝ => max z 0) := continuous_id.max continuous_const
  rw [intervalIntegral.integral_comp_sub_left (fun z : ℝ => max z 0) t, sub_zero,
    ← intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 (t-p)),
    positive_prim, positive_prim]
  ring

/-- Twice the area below `x+y=t` in the input rectangle. -/
def twiceArea (p q t : ℝ) : ℝ :=
  (max t 0)^2 - (max (t-p) 0)^2 - (max (t-q) 0)^2 + (max (t-p-q) 0)^2

theorem slice_integral (p q t : ℝ) :
    (∫ x in (0 : ℝ)..p, slice q t x) = twiceArea p q t / 2 := by
  have hc (r : ℝ) : IntervalIntegrable (fun x => max (r-x) 0) volume 0 p :=
    ((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable 0 p
  unfold slice twiceArea
  rw [intervalIntegral.integral_sub (hc t) (hc (t-q)), positive_integral, positive_integral,
    show t-q-p = t-p-q by ring]
  ring

private theorem pos_neg_sq (x : ℝ) :
    (max x 0)^2 + (max (-x) 0)^2 = x^2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  ring

/-- Reflection of the rectangle exchanges the two corner areas. -/
theorem twiceArea_reflect (p q t : ℝ) :
    twiceArea p q (p+q-t) = 2*p*q - twiceArea p q t := by
  unfold twiceArea
  rw [show p+q-t-p-q = -t by ring, show p+q-t-p = -(t-q) by ring,
    show p+q-t-q = -(t-p) by ring, show p+q-t = -(t-p-q) by ring]
  linarith only [pos_neg_sq t, pos_neg_sq (t-p), pos_neg_sq (t-q), pos_neg_sq (t-p-q)]

/-- Half of the excess fixes the right end of the lower diagonal strip. -/
def endpoint (p q a : ℝ) : ℝ := (p+q+a-1)/2

theorem area_optimal (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    twiceArea p q (endpoint p q a) - twiceArea p q (endpoint p q a-a) =
      sharpCost p q a := by
  let t := endpoint p q a
  have he : 2*t = p+q+a-1 := by unfold t endpoint; ring
  have hpq : 2*t ≤ p+q := by linarith only [he, ha.2]
  have hpa : 2*t ≤ p+a := by linarith only [he, hq.2]
  have hqa : 2*t ≤ q+a := by linarith only [he, hp.2]
  change twiceArea p q t - twiceArea p q (t-a) =
    trial p q a (max 0 (min (min p q) (min a t)))
  unfold twiceArea trial
  rw [max_eq_right (show t-p-q ≤ 0 by linarith [hp.1,hq.1]),
    max_eq_right (show t-a-p ≤ 0 by linarith [hp.1,ha.1]),
    max_eq_right (show t-a-q ≤ 0 by linarith [hq.1,ha.1]),
    max_eq_right (show t-a-p-q ≤ 0 by linarith [hp.1,hq.1,ha.1]), ← he]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, max_eq_right (show t-p ≤ 0 by linarith [hp.1]),
      max_eq_right (show t-q ≤ 0 by linarith [hq.1]),
      max_eq_right (show t-a ≤ 0 by linarith [ha.1]),
      max_eq_left (show min (min p q) (min a t) ≤ 0 from
        (min_le_right _ _).trans ((min_le_right _ _).trans ht))]
    ring
  rw [max_eq_left ht, max_eq_right (le_min (le_min hp.1 hq.1) (le_min ha.1 ht))]
  rcases le_total p t with h | h
  · have hq' : t ≤ q := by linarith only [hpq,h]
    have ha' : t ≤ a := by linarith only [hpa,h]
    rw [min_eq_left (h.trans hq'), min_eq_right ha', min_eq_left h,
      max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr hq'),
      max_eq_right (sub_nonpos.mpr ha')]
    ring
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total q t with k | k
  · have ha' : t ≤ a := by linarith only [hqa,k]
    rw [min_eq_right (k.trans h), min_eq_right ha', min_eq_left k,
      max_eq_left (sub_nonneg.mpr k), max_eq_right (sub_nonpos.mpr ha')]
    ring
  rw [max_eq_right (sub_nonpos.mpr k), min_eq_right ((min_le_right a t).trans (le_min h k))]
  rcases le_total a t with l | l
  · rw [min_eq_left l, max_eq_left (sub_nonneg.mpr l)]
    ring
  · rw [min_eq_right l, max_eq_right (sub_nonpos.mpr l)]
    ring

end LocalPollard.Arc
