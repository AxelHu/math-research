import TerminalDensity.LocalAdd.Base
import TerminalDensity.LocalAdd.Triple

/-! A translated intersection and union for real-valued profiles on the unit interval.
The only mass loss is the part of the translate cut off by the endpoints. -/

open MeasureTheory Set
noncomputable section
namespace TerminalDensity.LocalAdd
namespace Transform

variable {P Q T : ℝ → ℝ}

theorem band_meet (hp : Band P) (hq : Band Q) (t : ℝ) : Band (meet P Q t) := by
  refine ⟨⟨hp.meas.mul (hq.meas.comp (measurable_id.sub measurable_const)),
    fun x => mul_nonneg (hp.nn x) (hq.nn (x - t)), ?_⟩, ?_⟩
  · exact fun x => (mul_le_of_le_one_right (hp.nn x) (hq.top (x - t))).trans (hp.top x)
  · intro x hx
    simp only [meet, hp.out x hx, zero_mul]

theorem band_join (hp : Band P) (hq : Band Q) (t : ℝ) : Band (join P Q t) := by
  have hm : Measurable (fun y => Q y + (1-Q y)*P (y+t)) :=
    hq.meas.add (hq.om.meas.mul (hp.meas.comp (measurable_id.add measurable_const)))
  refine ⟨⟨hm.indicator measurableSet_Icc, ?_, ?_⟩, fun y hy => indicator_of_notMem hy _⟩
  · intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [join, indicator_of_mem hy]
      exact add_nonneg (hq.nn y) (mul_nonneg (hq.om.nn y) (hp.nn _))
    · rw [join, indicator_of_notMem hy]
  · intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [join, indicator_of_mem hy]
      have h : (1-Q y)*P (y+t) ≤ 1-Q y :=
        mul_le_of_le_one_right (hq.om.nn y) (hp.top _)
      linarith
    · rw [join, indicator_of_notMem hy]
      exact zero_le_one

theorem mass_join_ge (hp : Band P) (hq : Band Q) (t : ℝ) :
    mass Q ≤ mass (join P Q t) := by
  apply integral_mono hq.int (band_join hp hq t).int
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [join, indicator_of_mem hy]
    exact le_add_of_nonneg_right (mul_nonneg (hq.om.nn y) (hp.nn _))
  · rw [join, indicator_of_notMem hy, hq.out y hy]

/-- Exact conservation inside the observation window. -/
theorem mass_identity (hp : Band P) (hq : Band Q) (t : ℝ) :
    mass (meet P Q t) + mass (join P Q t) =
      mass Q + (prim P (1 + t) - prim P t) := by
  have hm : mass (meet P Q t) = mass (meet Q P (-t)) := by
    unfold mass
    rw [← integral_add_right_eq_self (meet P Q t) t]
    congr 1
    ext y
    simp only [meet, add_sub_cancel_right, sub_neg_eq_add, mul_comm]
  have hshift : Profile (fun y => P (y + t)) :=
    hp.comp (measurable_id.add measurable_const)
  have he : (∫ y in (0 : ℝ)..1, P (y+t)) = prim P (1+t) - prim P t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, hp.diff]
  have h1 := band_meet hq hp (-t)
  have h2 := band_join hp hq t
  rw [hm, h1.mass_eq, h2.mass_eq, hq.mass_eq, ← he,
    ← intervalIntegral.integral_add (h1.ii _ _) (h2.ii _ _),
    ← intervalIntegral.integral_add (hq.ii _ _) (hshift.ii _ _)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  simp only [meet, join, indicator_of_mem hy, sub_neg_eq_add]
  ring

/-- One end can lose mass. The other cannot, by monotonicity. -/
theorem shifted_mass_ge (hp : Band P) (t : ℝ) :
    mass P - |t| ≤ prim P (1+t) - prim P t := by
  have hmono : Monotone (prim P) := by
    intro x y hxy
    rw [← sub_nonneg, hp.diff]
    exact intervalIntegral.integral_nonneg hxy (fun u _ => hp.nn u)
  have hinc (u : ℝ) : |prim P (u+t) - prim P u| ≤ |t| := by
    simpa only [Real.dist_eq, add_sub_cancel_left, NNReal.coe_one, one_mul]
      using hp.lip.dist_le_mul (u+t) u
  rw [hp.mass_eq]
  change prim P 1 - |t| ≤ _
  rcases le_total 0 t with h | h
  · have h0 := (abs_le.mp (hinc 0)).2
    rw [zero_add, prim_zero] at h0
    linarith [hmono (show (1 : ℝ) ≤ 1+t by linarith)]
  · have h0 := hmono h
    rw [prim_zero] at h0
    linarith [(abs_le.mp (hinc 1)).1]

/-- The translated second summand uses only the part of P missing from the intersection. -/
theorem pair_le (hp : Band P) (hq : Band Q) (t x y : ℝ) :
    meet P Q t x * join P Q t y ≤
      meet P Q t x * Q y + Q (x-t) * ((P - meet P Q t) (y+t)) := by
  have hrem : (P - meet P Q t) (y+t) = (1-Q y)*P (y+t) := by
    simp only [Pi.sub_apply, meet, add_sub_cancel_right]
    ring
  have hr : 0 ≤ (P - meet P Q t) (y+t) := by
    rw [hrem]
    exact mul_nonneg (hq.om.nn y) (hp.nn _)
  have hu : join P Q t y ≤ Q y + (P - meet P Q t) (y+t) := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [join, indicator_of_mem hy, hrem]
    · rw [join, indicator_of_notMem hy]
      exact add_nonneg (hq.nn y) hr
  have hm : meet P Q t x ≤ Q (x-t) :=
    mul_le_of_le_one_left (hq.nn _) (hp.top x)
  calc
    _ ≤ meet P Q t x * (Q y + (P - meet P Q t) (y+t)) :=
      mul_le_mul_of_nonneg_left hu ((band_meet hp hq t).nn x)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hr)

/-- Simultaneous opposite translations leave the sum coordinate unchanged. -/
theorem triple_shift (P Q T : ℝ → ℝ) (t : ℝ) :
    triple (fun x => Q (x-t)) (fun y => P (y+t)) T = triple Q P T := by
  unfold triple
  calc
    _ = ∫ x, ∫ y, Q (x-t) * P y * T ((x-t)+y) := by
      congr 1
      ext x
      have hsum (y : ℝ) : x-t+(y+t) = x+y := by ring
      simpa only [hsum] using integral_add_right_eq_self (μ := volume)
        (fun y => Q (x-t) * P y * T ((x-t)+y)) t
    _ = _ := integral_sub_right_eq_self (μ := volume)
      (fun x => ∫ y, Q x * P y * T (x+y)) t

private theorem triple_sub_left {R : ℝ → ℝ} (hp : Integrable P) (hu : Integrable R)
    (hq : Integrable Q) (hr : Profile T) :
    triple (P - R) Q T = triple P Q T - triple R Q T := by
  have ha := triple_int hp hq hr
  have hb := triple_int hu hq hr
  have hc := triple_int (hp.sub hu) hq hr
  calc
    triple (P - R) Q T =
        ∫ z : ℝ × ℝ, (P - R) z.1 * Q z.2 * T (z.1+z.2) ∂(volume.prod volume) :=
      (integral_prod _ hc).symm
    _ = _ := by
      simp only [Pi.sub_apply, sub_mul, integral_sub ha hb, integral_prod _ ha,
        integral_prod _ hb]
      rfl

/-- Changing variables in the second summand restores exactly the missing part. -/
theorem triple_bound (hp : Band P) (hq : Band Q) (hr : Profile T) (t : ℝ) :
    triple (meet P Q t) (join P Q t) T ≤ triple P Q T := by
  have hm := (band_meet hp hq t).int
  have hrem := hp.int.sub hm
  have hnew := triple_int hm (band_join hp hq t).int hr
  have hfirst := triple_int hm hq.int hr
  have hshift := triple_int (hq.int.comp_sub_right t) (hrem.comp_add_right t) hr
  have h := integral_mono hnew (hfirst.add hshift) (by
    intro z
    simp only [Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (pair_le hp hq t z.1 z.2) (hr.nn _))
  simp only [Pi.add_apply, integral_add hfirst hshift, integral_prod _ hnew,
    integral_prod _ hfirst, integral_prod _ hshift] at h
  change triple (meet P Q t) (join P Q t) T ≤
    triple (meet P Q t) Q T +
      triple (fun x => Q (x-t)) (fun y => (P - meet P Q t) (y+t)) T at h
  rw [triple_shift, triple_swap hq.int hrem hr, triple_sub_left hp.int hm hq.int hr] at h
  linarith

/-- With an interior support margin the translate still lies in the unit window. -/
theorem inner_mass (hp : Band P) (hq : Band Q) {h t : ℝ}
    (hP : ∀ x ∉ Icc h (1-h), P x = 0) (ht : |t| ≤ h) :
    mass P + mass Q = mass (meet P Q t) + mass (join P Q t) := by
  have hs : Band (fun y => P (y+t)) := by
    refine ⟨hp.comp (measurable_id.add measurable_const), ?_⟩
    intro y hy
    apply hP
    intro hyt
    exact hy ⟨by linarith [hyt.1, (abs_le.mp ht).2], by linarith [hyt.2, (abs_le.mp ht).1]⟩
  have hmass : prim P (1+t) - prim P t = mass P := by
    calc
      _ = mass (fun y => P (y+t)) := by
        rw [hs.mass_eq, intervalIntegral.integral_comp_add_right, zero_add, hp.diff]
      _ = _ := integral_add_right_eq_self P t
  rw [mass_identity hp hq t, hmass, add_comm]

end Transform

/-- Intersection and union on the unit interval, with their total mass and triple cost. -/
theorem transform {P Q T : ℝ → ℝ} (hp : Band P) (hq : Band Q) (hr : Profile T) (t : ℝ) :
    Band (meet P Q t) ∧ Band (join P Q t) ∧
    mass (meet P Q t) = cross P Q t ∧ mass Q ≤ mass (join P Q t) ∧
    mass P + mass Q - |t| ≤ mass (meet P Q t) + mass (join P Q t) ∧
    triple (meet P Q t) (join P Q t) T ≤ triple P Q T := by
  refine ⟨Transform.band_meet hp hq t, Transform.band_join hp hq t, rfl,
    Transform.mass_join_ge hp hq t, ?_, Transform.triple_bound hp hq hr t⟩
  rw [Transform.mass_identity hp hq t]
  linarith [Transform.shifted_mass_ge hp t]

/-- The intersection inherits the interior support and the total mass is conserved. -/
theorem inner_transform {P Q T : ℝ → ℝ} (hp : Band P) (hq : Band Q) (hr : Profile T)
    {h t : ℝ} (hP : ∀ x ∉ Icc h (1-h), P x = 0) (ht : |t| ≤ h) :
    Band (meet P Q t) ∧ Band (join P Q t) ∧
    (∀ x ∉ Icc h (1-h), meet P Q t x = 0) ∧
    mass (meet P Q t) = cross P Q t ∧ mass Q ≤ mass (join P Q t) ∧
    mass P + mass Q = mass (meet P Q t) + mass (join P Q t) ∧
    triple (meet P Q t) (join P Q t) T ≤ triple P Q T := by
  refine ⟨Transform.band_meet hp hq t, Transform.band_join hp hq t, ?_, rfl,
    Transform.mass_join_ge hp hq t, Transform.inner_mass hp hq hP ht,
    Transform.triple_bound hp hq hr t⟩
  intro x hx
  simp only [meet, hP x hx, zero_mul]

end TerminalDensity.LocalAdd
