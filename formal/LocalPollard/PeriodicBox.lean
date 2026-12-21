import LocalPollard.PeriodicArc

/-! The exact one-period cost, including saturation and zero-length faces. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.Arc

variable {p q a t x : ℝ}

private theorem arc_row (hq : 0 ≤ q) (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : t ≤ 1) (hx : 0 < x) (hb : x+q ≤ t-a+2) :
    (∫ y in (0 : ℝ)..q, arc a t (x+y)) =
      (slice q t x - slice q (t-a) x) + (slice q (t+1) x - slice q (t-a+1) x) := by
  have hi (s : ℝ) : IntervalIntegrable (fun y => gate s (x+y)) volume 0 q :=
    ((gate_profile s).comp (g := fun y => x+y) (measurable_const.add measurable_id)).ii _ _
  have he : (∫ y in (0 : ℝ)..q, arc a t (x+y)) =
      ∫ y in (0 : ℝ)..q, (gate t (x+y) - gate (t-a) (x+y)) +
        (gate (t+1) (x+y) - gate (t-a+1) (x+y)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hq]
    intro y hy
    exact arc_strips ha ht (add_pos_of_pos_of_nonneg hx hy.1) ((add_le_add_right hy.2 x).trans hb)
  rw [he, intervalIntegral.integral_add ((hi t).sub (hi (t-a)))
      ((hi (t+1)).sub (hi (t-a+1))),
    intervalIntegral.integral_sub (hi t) (hi (t-a)),
    intervalIntegral.integral_sub (hi (t+1)) (hi (t-a+1))]
  simp only [gate_integral hq]

theorem box_integral (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..p, ∫ y in (0 : ℝ)..q, arc a (endpoint p q a) (x+y)) =
      sharpCost p q a := by
  let t := endpoint p q a
  have he : 2*t = p+q+a-1 := by unfold t endpoint; ring
  have ht : t ≤ 1 := by linarith [hp.2,hq.2,ha.2]
  have hs : (∫ x in (0 : ℝ)..p, ∫ y in (0 : ℝ)..q, arc a t (x+y)) =
      ∫ x in (0 : ℝ)..p,
        (slice q t x - slice q (t-a) x) + (slice q (t+1) x - slice q (t-a+1) x) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hp.1]
    refine ae_of_all _ fun x hx => ?_
    exact arc_row hq.1 ha ht hx.1 (by linarith [hx.2])
  have hi (s : ℝ) : IntervalIntegrable (slice q s) volume 0 p :=
    (slice_continuous q s).intervalIntegrable 0 p
  rw [intervalIntegral.integral_add ((hi t).sub (hi (t-a)))
      ((hi (t+1)).sub (hi (t-a+1))),
    intervalIntegral.integral_sub (hi t) (hi (t-a)),
    intervalIntegral.integral_sub (hi (t+1)) (hi (t-a+1))] at hs
  simp only [slice_integral] at hs
  rw [show t+1 = p+q-(t-a) by linarith, show t-a+1 = p+q-t by linarith,
    twiceArea_reflect, twiceArea_reflect] at hs
  change (∫ x in (0 : ℝ)..p, ∫ y in (0 : ℝ)..q, arc a t (x+y)) = _
  rw [hs, ← area_optimal hp hq ha]
  change _ = twiceArea p q t - twiceArea p q (t-a)
  ring

theorem unit_integral (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      arc p p x * arc q q y * arc a (endpoint p q a) (x+y)) = sharpCost p q a := by
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, cut_input hq]
  rw [cut_input hp, box_integral hp hq ha]

end LocalPollard.Arc
