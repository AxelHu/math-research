import TerminalDensity.LocalAdd.Triple

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q T : ℝ → ℝ} {c h u : ℝ}

/-- Only the averages on one prescribed length are tested. -/
def Tested (T : ℝ → ℝ) (h c : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u+h ≤ 2 → c*h ≤ block T u h

def Cap (P : ℝ → ℝ) (h C : ℝ) : Prop :=
  ∀ u : ℝ, block P u h ≤ C*h

theorem row_bound (hp : Band P) (hr : Profile T) (test : Tested T h c)
    (hh : 0 < h) (hu : 0 ≤ u) (hv : u+h ≤ 1) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    block P u h - (1-c)*h ≤ ∫ x, P x * T (y+x) := by
  have ha : u ≤ u+h := by linarith
  have hb := test (y+u) (add_nonneg hy.1 hu) (by linarith [hy.2])
  have hg := hr.comp (g := fun x => y+x) (measurable_const.add measurable_id)
  have hi : Integrable (fun x => P x * T (y+x)) :=
    hp.int.mul_bdd hg.meas.aestronglyMeasurable (ae_of_all _ hg.bound)
  have ht : (∫ x in u..u+h, P x + T (y+x) - 1) ≤ ∫ x in u..u+h, P x * T (y+x) :=
    intervalIntegral.integral_mono_on ha (((hp.ii _ _).add (hg.ii _ _)).sub
      intervalIntegrable_const) hi.intervalIntegrable (fun x _ => by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hp.top x)) (sub_nonneg.mpr (hr.top (y+x)))])
  rw [intervalIntegral.integral_sub ((hp.ii _ _).add (hg.ii _ _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hp.ii _ _) (hg.ii _ _), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_comp_add_left, ← add_assoc] at ht
  have hb' : (∫ x in u..u+h, P x * T (y+x)) ≤ ∫ x, P x * T (y+x) := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_le_integral hi (ae_of_all _ fun x =>
      mul_nonneg (hp.nn x) (hr.nn _))
  unfold block at *
  linarith only [ht,hb,hb']

theorem test_product (hp : Band P) (hq : Band Q) (hr : Profile T) (test : Tested T h c)
    (hh : 0 < h) (hu : 0 ≤ u) (hv : u+h ≤ 1) :
    mass Q * (block P u h - (1-c)*h) ≤ triple P Q T := by
  rw [triple_swap hp.int hq.int hr]
  unfold triple mass
  rw [← integral_mul_const]
  refine integral_mono (hq.int.mul_const _)
    (triple_int hq.int hp.int hr).integral_prod_left ?_
  intro y
  change Q y * _ ≤ ∫ x, Q y * P x * T (y+x)
  simp_rw [mul_assoc (Q y), integral_const_mul]
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact mul_le_mul_of_nonneg_left (row_bound hp hr test hh hu hv hy) (hq.nn y)
  rw [hq.out y hy, zero_mul, zero_mul]

theorem extend_cap (hp : Band P) (hh : 0 < h) (hh' : h ≤ 1)
    {C : ℝ} (hcap : ∀ u : ℝ, 0 ≤ u → u+h ≤ 1 → block P u h ≤ C*h) : Cap P h C := by
  intro u
  let v := max 0 (min u (1-h))
  have hv : 0 ≤ v := le_max_left _ _
  have hvt : v + h ≤ 1 := by
    have ha : v ≤ 1-h := max_le (sub_nonneg.mpr hh') (min_le_right _ _)
    linarith
  apply le_trans _ (hcap v hv hvt)
  unfold block
  rw [intervalIntegral.integral_of_le (by linarith : u ≤ u+h),
    intervalIntegral.integral_of_le (by linarith : v ≤ v+h),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_mono (hp.int.indicator measurableSet_Icc) (hp.int.indicator measurableSet_Icc) ?_
  intro x
  change (Icc u (u+h)).indicator P x ≤ (Icc v (v+h)).indicator P x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hu : x ∈ Icc u (u+h)
    · have ht : x ∈ Icc v (v+h) := by
        constructor
        · exact max_le hx.1 ((min_le_left _ _).trans hu.1)
        · have hn : x-h ≤ min u (1-h) := le_min (by linarith [hu.2]) (by linarith [hx.2])
          linarith [hn.trans (le_max_right (0 : ℝ) (min u (1-h)))]
      rw [indicator_of_mem hu, indicator_of_mem ht]
    rw [indicator_of_notMem hu]
    exact indicator_nonneg (fun x _ => hp.nn x) x
  simp only [indicator, hp.out x hx, ite_self, le_refl]

theorem window (hp : Band P) (hq : Band Q) (hr : Profile T)
    {η : ℝ} (he : 0 < η) (hh : 0 < h) (hh' : h ≤ 1)
    (test : Tested T h (c-η/2)) (hQ : η^2 ≤ mass Q)
    (hJ : triple P Q T ≤ η^3*h/2) : Cap P h (1-c+η) := by
  apply extend_cap hp hh hh'
  intro u hu hv
  have hw := test_product hp hq hr test hh hu hv
  by_contra! ha
  have hd : η*h/2 < block P u h - (1-(c-η/2))*h := by linarith only [ha]
  have hm := mul_lt_mul_of_pos_left hd (show 0 < mass Q by linarith [sq_pos_of_pos he])
  have hs := mul_le_mul_of_nonneg_right hQ (show 0 ≤ η*h/2 by positivity)
  linarith only [hm,hs,hw,hJ]

end TerminalDensity.LocalAdd
