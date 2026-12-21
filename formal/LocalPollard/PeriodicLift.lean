import LocalPollard.PeriodicArc

/-! Lifting a period-one profile to a prescribed number of copies on the unit interval. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.Arc

variable {P Q T : ℝ → ℝ} {n : ℕ} {h a : ℝ}

theorem full_period (hp : Profile P) (hf : Function.Periodic P 1) (u : ℝ) :
    (∫ x in u..u+1, P x) = ∫ x in (0 : ℝ)..1, P x := by
  have ht : (∫ x in (1 : ℝ)..u+1, P x) = ∫ x in (0 : ℝ)..u, P x := by
    have hg := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := u) P 1
    rw [zero_add] at hg
    rw [← hg]
    exact intervalIntegral.integral_congr fun {x} _ => hf x
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hp.ii 0 u) (hp.ii u (u+1))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hp.ii 0 1) (hp.ii 1 (u+1))
  linarith only [ht,h₁,h₂]

theorem arc_full (ha : a ∈ Icc (0 : ℝ) 1) (t u : ℝ) :
    (∫ x in u..u+1, arc a t x) = a := by
  have hs : arc a t = fun x => arc a a (x+(a-t)) := by
    ext x
    unfold arc
    rw [show a-(x+(a-t)) = t-x by ring]
  rw [hs, intervalIntegral.integral_comp_add_right, add_right_comm,
    full_period (arc_profile a a) (arc_periodic a a), arc_mass ha]

theorem repeated_integral (hp : Profile P) (hf : Function.Periodic P 1)
    (hn : 0 < (n : ℝ)) :
    (∫ x in (0 : ℝ)..1, P (n*x)) = ∫ x in (0 : ℝ)..1, P x := by
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i : ℝ)) (n := n) (f := P) (μ := volume) (fun _ _ => hp.ii _ _)
  simp only [Nat.cast_succ, Nat.cast_zero, full_period hp hf, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have hd := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) P (n : ℝ)
  rw [smul_eq_mul, mul_one, mul_zero] at hd
  exact mul_left_cancel₀ hn.ne' (hd.trans hs.symm)

def onUnit (P : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun x => P (n*x))

theorem onUnit_band (hp : Profile P) (n : ℕ) : Band (onUnit P n) := by
  have hd := hp.comp (g := fun x => n*x) (measurable_const.mul measurable_id)
  refine ⟨⟨hd.meas.indicator measurableSet_Ioc, indicator_nonneg (fun x _ => hd.nn x), ?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [onUnit, indicator_of_mem hx]
      exact hd.top x
    rw [onUnit, indicator_of_notMem hx]
    exact zero_le_one
  · intro x hx
    exact indicator_of_notMem (show x ∉ Ioc (0 : ℝ) 1 from
      fun h => hx ⟨h.1.le, h.2⟩) _

theorem onUnit_mass (ha : a ∈ Icc (0 : ℝ) 1) (hn : 0 < (n : ℝ)) :
    mass (onUnit (arc a a) n) = a := by
  rw [mass, onUnit, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    repeated_integral (arc_profile a a) (arc_periodic a a) hn, arc_mass ha]

theorem repeated_tested (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ)
    (hn : 0 < (n : ℝ)) (he : (n : ℝ)*h = 1) :
    Tested (fun z => arc a t (n*z)) h a := by
  intro u _ _
  have hd := intervalIntegral.smul_integral_comp_mul_left
    (a := u) (b := u+h) (arc a t) (n : ℝ)
  rw [smul_eq_mul, mul_add, he, arc_full ha] at hd
  apply le_of_mul_le_mul_left _ hn
  unfold block
  rw [hd, mul_left_comm, he, mul_one]

private theorem product_profile (hp : Profile P) (hq : Profile Q) :
    Profile (fun x => P x * Q x) :=
  ⟨hp.meas.mul hq.meas, fun x => mul_nonneg (hp.nn x) (hq.nn x),
    fun x => (mul_le_of_le_one_right (hp.nn x) (hq.top x)).trans (hp.top x)⟩

def row (P Q T : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, P x * Q y * T (x+y)

theorem row_profile (hp : Profile P) (hq : Profile Q) (ht : Profile T) :
    Profile (row P Q T) := by
  have hi (x : ℝ) : Profile (fun y => P x * Q y * T (x+y)) :=
    product_profile (product_profile
      (show Profile (fun _ => P x) from ⟨measurable_const, fun _ => hp.nn x,
        fun _ => hp.top x⟩) hq)
      (ht.comp (g := fun y => x+y) (measurable_const.add measurable_id))
  constructor
  · have hm : Measurable (fun z : ℝ × ℝ => P z.1 * Q z.2 * T (z.1+z.2)) :=
      ((hp.meas.comp measurable_fst).mul (hq.meas.comp measurable_snd)).mul
        (ht.meas.comp (measurable_fst.add measurable_snd))
    change Measurable (fun x => ∫ y in (0 : ℝ)..1, P x * Q y * T (x+y))
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  · exact fun x => intervalIntegral.integral_nonneg zero_le_one (fun y _ => (hi x).nn y)
  · intro x
    have hu := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
      ((hi x).ii _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun y _ => (hi x).top y)
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hu

theorem row_periodic (hp : Function.Periodic P 1) (Q : ℝ → ℝ) (ht : Function.Periodic T 1) :
    Function.Periodic (row P Q T) 1 := by
  intro x
  unfold row
  apply intervalIntegral.integral_congr
  intro y _
  change P (x+1) * Q y * T (x+1+y) = P x * Q y * T (x+y)
  rw [hp x, add_right_comm x 1, ht (x+y)]

end LocalPollard.Arc
