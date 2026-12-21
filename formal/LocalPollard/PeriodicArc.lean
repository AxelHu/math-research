import LocalPollard.PeriodicArea
import Mathlib.MeasureTheory.Function.Floor

/-! A periodic half-open arc and the two copies met by a sum of input coordinates. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.Arc

variable {p q a t s : ℝ}

/-- The period-one indicator of the arc `(t-a,t]`. -/
def arc (a t s : ℝ) : ℝ := if Int.fract (t-s) < a then 1 else 0

theorem arc_profile (a t : ℝ) : Profile (arc a t) where
  meas := Measurable.ite
    (measurableSet_lt (measurable_const.sub measurable_id).fract measurable_const)
    measurable_const measurable_const
  nn x := by unfold arc; split <;> simp
  top x := by unfold arc; split <;> simp

theorem arc_periodic (a t : ℝ) : Function.Periodic (arc a t) 1 := by
  intro x
  unfold arc
  rw [← sub_sub, Int.fract_sub_one]

private theorem arc_local (a : ℝ) (hlo : t-1 < s) (hhi : s ≤ t) :
    arc a t s = if t-a < s then 1 else 0 := by
  unfold arc
  rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hhi, by linarith⟩]
  simp only [sub_lt_comm]

private theorem arc_next (a : ℝ) (hlo : t < s) (hhi : s ≤ t+1) :
    arc a t s = if t-a+1 < s then 1 else 0 := by
  have he : arc a t s = arc a t (s-1) := by
    simpa only [sub_add_cancel] using arc_periodic a t (s-1)
  rw [he, arc_local a (by linarith : t-1 < s-1) (by linarith : s-1 ≤ t)]
  simp only [lt_sub_iff_add_lt]

theorem input_arc (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    arc p p s = gate p s := by
  unfold gate
  rcases le_or_gt s p with h | h
  · rw [if_pos h, arc_local p (by linarith [hp.2,hs.1]) h, sub_self, if_pos hs.1]
  · rw [if_neg h.not_ge, arc_next p h (by linarith [hp.1,hs.2]), sub_self, zero_add,
      if_neg hs.2.not_gt]

/-- Cutting a unit-period integral by the input arc keeps exactly the input interval. -/
theorem cut_input (hp : p ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, arc p p x * f x) = ∫ x in (0 : ℝ)..p, f x := by
  rw [← intervalIntegral.integral_indicator (f := f) hp]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  refine ae_of_all _ fun x hx => ?_
  rw [input_arc hp hx]
  by_cases hx' : x ≤ p <;> simp [gate, Set.indicator, hx']

theorem arc_mass (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, arc p p x) = p := by
  simpa using cut_input hp (fun _ => 1)

/-- In the sum range of the input rectangle only the two indicated arc copies occur. -/
theorem arc_strips (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ≤ 1) (hs : 0 < s)
    (hb : s ≤ t-a+2) :
    arc a t s = (gate t s - gate (t-a) s) + (gate (t+1) s - gate (t-a+1) s) := by
  have h₁ : t-a ≤ t := sub_le_self t ha.1
  have h₂ : t ≤ t-a+1 := by linarith [ha.2]
  have h₃ : t-a+1 ≤ t+1 := by linarith
  unfold gate
  rcases le_or_gt s t with h | h
  · rw [arc_local a (by linarith) h, if_pos h, if_pos (h.trans (h₂.trans h₃)),
      if_pos (h.trans h₂)]
    rcases le_or_gt s (t-a) with hh | hh
    · rw [if_pos hh, if_neg hh.not_gt]; ring
    · rw [if_pos hh, if_neg hh.not_ge]; ring
  rw [if_neg h.not_ge, if_neg (not_le.mpr (h₁.trans_lt h))]
  rcases le_or_gt s (t+1) with k | k
  · rw [arc_next a h k, if_pos k]
    rcases le_or_gt s (t-a+1) with hh | hh
    · rw [if_pos hh, if_neg hh.not_gt]; ring
    · rw [if_pos hh, if_neg hh.not_ge]; ring
  have he : arc a t s = arc a t (s-1) := by
    simpa only [sub_add_cancel] using arc_periodic a t (s-1)
  rw [if_neg k.not_ge, if_neg (not_le.mpr (h₃.trans_lt k)), he,
    arc_next a (by linarith : t < s-1) (by linarith : s-1 ≤ t+1),
    if_neg (by linarith : ¬ t-a+1 < s-1)]
  ring

end LocalPollard.Arc
