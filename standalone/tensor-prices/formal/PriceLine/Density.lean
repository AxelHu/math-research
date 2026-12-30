module

public import PriceLine.Arc
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The cubic scaling law for mixed densities

Fix one angle and choose one orientation for the second angle. Write d
for their positive angular separation. In m = k+3 sites there are k+1
remaining angles z in this local chart. A scale s comparable to d yields
the mixed derivative bound C R / s^k and support in a cube of radius s.
Here we deduce the linear marginal bound and the uniform domination by
the chord Jacobian using product Lebesgue measure.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open MeasureTheory Finset

abbrev Chart (k : ℕ) := Fin (k+1) → ℝ

/-- The scale and derivative estimates are inputs. There is no assumed
bound on the integral of a slice or on the joint total variation. -/
structure Cubic {k : ℕ} (C K R : ℝ) (G : ℝ × Chart k → ℝ) : Prop where
  constant : 0 ≤ C
  factor : 0 ≤ K
  radius : 0 ≤ R
  measurable : Measurable G
  estimate : ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ z, G (d,z) ≠ 0 →
    ∃ s : ℝ, d ≤ s ∧ s ≤ K*d ∧ (∀ i, |z i| ≤ s) ∧ |G (d,z)| ≤ C*R/s^k

variable {k : ℕ} {C K R d : ℝ} {G : ℝ × Chart k → ℝ}

def box (k : ℕ) (r : ℝ) : Set (Chart k) :=
  Set.Icc (fun _ => -r) (fun _ => r)

theorem volume_box {r : ℝ} (hr : 0 ≤ r) :
    volume.real (box k r) = (2*r)^(k+1) := by
  rw [box,measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [sub_neg_eq_add,← two_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r),
    prod_const,card_univ,Fintype.card_fin]

theorem Cubic.support (h : Cubic C K R G) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    {z : Chart k} (hz : G (d,z) ≠ 0) : z ∈ box k (K*d) := by
  obtain ⟨s,_,hs,hi,_⟩ := h.estimate d hd z hz
  exact ⟨fun i => (abs_le.mp ((hi i).trans hs)).1,fun i => (abs_le.mp ((hi i).trans hs)).2⟩

theorem Cubic.bound (h : Cubic C K R G) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (z : Chart k) : |G (d,z)| ≤ C*R/d^k := by
  by_cases hz : G (d,z) = 0
  · rw [hz,abs_zero]
    exact div_nonneg (mul_nonneg h.constant h.radius) (pow_nonneg hd.1.le _)
  obtain ⟨s,hs,_,_,hb⟩ := h.estimate d hd z hz
  exact hb.trans (div_le_div_of_nonneg_left (mul_nonneg h.constant h.radius)
    (pow_pos hd.1 k) (pow_le_pow_left₀ hd.1.le hs k))

theorem Cubic.slice_integrable (h : Cubic C K R G) (hd : d ∈ Set.Ioc (0 : ℝ) 1) :
    Integrable (fun z => G (d,z)) := by
  have hm : Measurable (fun z : Chart k => G (d,z)) :=
    h.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : IntegrableOn (fun z => G (d,z)) (box k (K*d)) :=
    IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable (C*R/d^k)
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h.bound hd z)
  have he : (box k (K*d)).indicator (fun z => G (d,z)) = fun z => G (d,z) := by
    funext z
    by_cases hz : G (d,z) = 0
    · simp [Set.indicator,hz]
    exact Set.indicator_of_mem (h.support hd hz) _
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hi

/-- The k singular powers cancel and one power of d remains. -/
theorem Cubic.marginal (h : Cubic C K R G) (hd : d ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ z, |G (d,z)| ≤ (2*K)^(k+1) * C * R * d := by
  have he : ∀ z ∉ box k (K*d), |G (d,z)| = 0 := by
    intro z hz
    exact abs_eq_zero.mpr (Classical.byContradiction fun hn => hz (h.support hd hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (setIntegral_mono_on ((h.slice_integrable hd).abs.integrableOn)
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun z _ => h.bound hd z)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  change volume.real (box k (K*d)) * (C*R/d^k) ≤ _
  rw [volume_box (mul_nonneg h.factor hd.1.le),
    ← mul_assoc 2 K d,mul_pow,pow_succ d,← mul_div_assoc]
  have hn := (pow_pos hd.1 k).ne'
  apply le_of_eq
  apply (div_eq_iff hn).mpr
  ring

/-- The density dθ dt/2 on unoriented lines contributes the additional
factor 1/2 to the endpoint Jacobian in this chart. -/
def chordJac (R d : ℝ) : ℝ := R * |Real.sin (d/2)| / 4

theorem sin_half_lower (hd : d ∈ Set.Ioc (0 : ℝ) 1) : d ≤ 3 * |Real.sin (d/2)| := by
  have h₁ : d^2 ≤ 1 := by nlinarith [hd.1,hd.2]
  have h₂ : d^3 ≤ d := by nlinarith [mul_le_mul_of_nonneg_left h₁ hd.1.le]
  linarith only [h₂,hd.1,Real.sin_ge_sub_cube (div_nonneg hd.1.le (by norm_num : (0:ℝ) ≤ 2)),
    le_abs_self (Real.sin (d/2))]

theorem Cubic.jacobian (h : Cubic C K R G) (hd : d ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ z, |G (d,z)| ≤ 12 * (2*K)^(k+1) * C * chordJac R d := by
  have hn : 0 ≤ (2*K)^(k+1) * C * R :=
    mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h.factor) _) h.constant) h.radius
  refine (h.marginal hd).trans ?_
  rw [chordJac]
  linarith only [mul_le_mul_of_nonneg_left (sin_half_lower hd) hn]

end PhasePrices.Line
