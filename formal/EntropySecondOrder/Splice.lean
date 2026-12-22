import EntropySecondOrder.FirstScale
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A differentiable entropy power from two growth estimates

The argument of the power is the exponential of the entropy. Both
quadratic pieces have the same value and derivative at the threshold.
-/

noncomputable section
open Filter Real Set
open scoped Topology

namespace EntropySecondOrder

def splice (C z : ℝ) := (z-1)^2 - (max (z-C) 0)^2 / C

def spliceSlope (C z : ℝ) := 2 * (z-1) - 2 * max (z-C) 0 / C

variable {C z : ℝ}

theorem splice_low (hz : z ≤ C) : splice C z = (z-1)^2 := by
  simp [splice,max_eq_right (sub_nonpos.mpr hz)]

theorem splice_high (hC : 0 < C) (hz : C ≤ z) :
    splice C z = (C-1) * (z^2-C) / C := by
  rw [splice,max_eq_left (sub_nonneg.mpr hz)]
  field_simp
  ring

theorem spliceSlope_low (hz : z ≤ C) : spliceSlope C z = 2 * (z-1) := by
  simp [spliceSlope,max_eq_right (sub_nonpos.mpr hz)]

theorem spliceSlope_high (hC : 0 < C) (hz : C ≤ z) :
    spliceSlope C z = 2 * (C-1) * z / C := by
  rw [spliceSlope,max_eq_left (sub_nonneg.mpr hz)]
  field_simp
  ring

theorem splice_deriv (hC : 0 < C) (x : ℝ) :
    HasDerivAt (splice C) (spliceSlope C x) x := by
  have lo (h : x ≤ C) : HasDerivWithinAt (splice C) (spliceSlope C x) (Iic C) x := by
    rw [spliceSlope_low h]
    have d : HasDerivAt (fun w : ℝ => (w-1)^2) (2*(x-1)) x := by
      simpa using ((hasDerivAt_id' x).sub_const 1).pow 2
    exact d.hasDerivWithinAt.congr (fun _ ht => splice_low ht) (splice_low h)
  have hi (h : C ≤ x) : HasDerivWithinAt (splice C) (spliceSlope C x) (Ici C) x := by
    rw [spliceSlope_high hC h]
    have d : HasDerivAt (fun w : ℝ => (C-1) * (w^2-C) / C) (2 * (C-1) * x / C) x := by
      convert ((((hasDerivAt_id' x).pow 2).sub_const C).const_mul (C-1)).div_const C using 1
      ring
    exact d.hasDerivWithinAt.congr (fun _ ht => splice_high hC ht) (splice_high hC h)
  rcases lt_trichotomy x C with h|h|h
  · exact (lo h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((lo h.le).union (hi h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  exact (hi h.le).hasDerivAt (Ici_mem_nhds h)

theorem splice_continuous (hC : 0 < C) : Continuous (splice C) :=
  continuous_iff_continuousAt.mpr (fun z => (splice_deriv hC z).continuousAt)

theorem splice_increasing (hC : 1 < C) : StrictMonoOn (splice C) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (splice_continuous (zero_lt_one.trans hC)).continuousOn
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  have hp := zero_lt_one.trans hC
  rw [(splice_deriv hp x).deriv]
  rcases le_total x C with h|h
  · rw [spliceSlope_low h]
    exact mul_pos (by norm_num) (sub_pos.mpr hx)
  · rw [spliceSlope_high hp h]
    have ha := sub_pos.mpr hC
    have hb := zero_lt_one.trans hx
    positivity

@[simp] theorem splice_one (hC : 1 ≤ C) : splice C 1 = 0 := by
  rw [splice_low hC]
  norm_num

theorem splice_pos (hC : 1 < C) (hz : 1 < z) : 0 < splice C z := by
  rw [← splice_one hC.le]
  exact splice_increasing hC self_mem_Ici hz.le hz

end EntropySecondOrder
