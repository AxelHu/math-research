import TerminalDensity.LocalAdd.Core

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

/-- The mass of this band is the triple cost. Its correlation with
a translate of the second band accounts for one part of the cost
after an intersection and union. -/
def weighted (P Q T : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, P x * Q y * T (x+y)

theorem weighted_band (hp : Band P) (hq : Band Q) (hr : Profile T) :
    Band (weighted P Q T) := by
  refine ⟨⟨?_,fun x => integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hp.nn x) (hq.nn y)) (hr.nn _),?_⟩,?_⟩
  · have hm : Measurable (fun z : ℝ × ℝ => P z.1 * Q z.2 * T (z.1+z.2)) :=
      ((hp.meas.comp measurable_fst).mul (hq.meas.comp measurable_snd)).mul
        (hr.meas.comp (measurable_fst.add measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · intro x
    refine le_trans (integral_mono (triple_int_row P hq.int hr x) hq.int ?_) hq.mass_le
    intro y
    exact (mul_le_of_le_one_right (mul_nonneg (hp.nn x) (hq.nn y)) (hr.top _)).trans
      (mul_le_of_le_one_left (hq.nn y) (hp.top x))
  intro x hx
  simp only [weighted, hp.out x hx, zero_mul, integral_zero]

theorem weighted_cross (P Q T : ℝ → ℝ) (t : ℝ) :
    triple (meet P Q t) Q T = cross (weighted P Q T) Q t := by
  unfold triple cross weighted
  congr 1
  ext x
  rw [← integral_mul_const]
  congr 1
  ext y
  unfold meet
  ring

/-- A second bound on the price of the transformed pair. Each
summand keeps a factor at the scale where a shift will be averaged. -/
theorem two_weights (hp : Band P) (hq : Band Q) (hr : Profile T) (t : ℝ) :
    triple (meet P Q t) (join P Q t) T ≤
      cross (weighted P Q T) Q t + cross (weighted Q P T) P (-t) := by
  have hm := Transform.band_meet hp hq t
  have hk := Transform.band_meet hq hp (-t)
  have hj := Transform.band_join hp hq t
  have hnew := triple_int hm.int hj.int hr
  have hfirst := triple_int hm.int hq.int hr
  have hshift := triple_int (hk.int.comp_sub_right t) (hp.int.comp_add_right t) hr
  have hjoin (y : ℝ) : join P Q t y ≤ Q y + P (y+t) := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [join, indicator_of_mem hy]
      exact add_le_add le_rfl (mul_le_of_le_one_left (hp.nn _) (hq.om.top _))
    rw [join, indicator_of_notMem hy]
    exact add_nonneg (hq.nn _) (hp.nn _)
  have h := integral_mono hnew (hfirst.add hshift) (by
    intro z
    have he : meet Q P (-t) (z.1-t) = meet P Q t z.1 := by
      simp only [meet, sub_neg_eq_add, sub_add_cancel, mul_comm]
    simp only [Pi.add_apply, ← add_mul, he, ← mul_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hjoin z.2) (hm.nn z.1)) (hr.nn _))
  simp only [Pi.add_apply, integral_add hfirst hshift, integral_prod _ hnew,
    integral_prod _ hfirst, integral_prod _ hshift] at h
  change triple (meet P Q t) (join P Q t) T ≤
    triple (meet P Q t) Q T +
      triple (fun x => meet Q P (-t) (x-t)) (fun y => P (y+t)) T at h
  rw [Transform.triple_shift, weighted_cross, weighted_cross] at h
  exact h

theorem cross_integral_le (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (hb : ∀ u, block Q u (2*h) ≤ 3*d*h) :
    (∫ t in -h..h, cross P Q t) ≤ 3*d*h*mass P := by
  have hcap : Cap Q h 1 := by
    intro x
    have hi := intervalIntegral.integral_mono_on (show x ≤ x+h by linarith)
      (hq.ii _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun u _ => hq.top u)
    simpa only [block, intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul,
      add_sub_cancel_left] using hi
  rw [integral_cross hp hq, mass, ← integral_const_mul]
  refine integral_mono (near_product_int hp hq hh hcap) (hp.int.const_mul _) ?_
  intro x
  have ha := hb (x-h)
  unfold block at ha
  rw [show x-h+2*h=x+h by ring] at ha
  change P x * nearAvg Q h x ≤ 3*d*h * P x
  rw [mul_comm (P x)]
  exact mul_le_mul_of_nonneg_right ha (hp.nn x)

end LocalPollard
