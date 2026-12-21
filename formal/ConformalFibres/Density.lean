import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-! A normalized Lp estimate on arbitrarily small descendant images forces
the reference measure on the geometric image to be absolutely continuous
with respect to the parent image law. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

variable {Y : Type*} [MeasurableSpace Y]

/-- Hölder's inequality for the mass of a target set. -/
theorem mass_le_volume {m : Measure Y} {h : Y → ℝ≥0∞}
    {p q : ℝ} {A : Set Y} (hpq : p.HolderConjugate q)
    (hh : Measurable h) (hA : MeasurableSet A) :
    m.withDensity h A ≤ (∫⁻ z, h z ^ p ∂m) ^ (1 / p) * (m A) ^ (1 / q) := by
  have hq : 0 < q := hpq.symm.pos
  have hind : Measurable (A.indicator (1 : Y → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq m hpq hh.aemeasurable hind.aemeasurable
  have hem : h * A.indicator (1 : Y → ℝ≥0∞) = A.indicator h := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hep : (fun x => (A.indicator (1 : Y → ℝ≥0∞) x) ^ q) = A.indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx, ENNReal.zero_rpow_of_pos hq]
  rw [hem, lintegral_indicator hA, hep, lintegral_indicator_one hA] at hHol
  rw [withDensity_apply h hA]
  exact hHol

/-- The relative-volume bound with the constant in the rescaled Lp norm. -/
theorem mass_le_relative_volume {m : Measure Y} {h : Y → ℝ≥0∞}
    {p q : ℝ} {C : ℝ≥0∞} {A B : Set Y} (hpq : p.HolderConjugate q)
    (hh : Measurable h) (hA : MeasurableSet A)
    (hLp : (∫⁻ z, h z ^ p ∂m) ^ (1 / p) ≤ C / (m B) ^ (1 / q)) :
    m.withDensity h A ≤ C * (m A / m B) ^ (1 / q) := by
  have hq : 0 < q := hpq.symm.pos
  have hHol := mass_le_volume (m := m) hpq hh hA
  refine hHol.trans ((mul_le_mul_left hLp _).trans ?_)
  rw [ENNReal.div_rpow_of_nonneg _ _ (div_pos one_pos hq).le,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  exact le_of_eq (by ac_rfl)

variable [MetricSpace Y]

/-- At a given output point, the exponent and the finite constant may depend
on the point. Both remain fixed along the shrinking sequence. The descendant
measures can come from overlapping symbolic images. -/
def DescendantsAt (m ν : Measure Y) (y : Y) : Prop :=
  ∃ (p q : ℝ) (C : ℝ≥0∞) (r : ℕ → ℝ) (h : ℕ → Y → ℝ≥0∞),
    p.HolderConjugate q ∧ C ≠ ∞ ∧ Tendsto r atTop (𝓝[>] 0) ∧
      ∀ n, Measurable (h n) ∧ m.withDensity (h n) ≪ ν ∧
        m.withDensity (h n) (closedBall y (r n)) = 1 ∧
        (∫⁻ z, h n z ^ p ∂m) ^ (1 / p) ≤ C / (m (closedBall y (r n))) ^ (1 / q)

variable [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]

/-- A null set of the parent law has no reference density point among the
points with normalized descendant bounds. No measurability of the image
set is needed in this direction. -/
theorem image_restrict_ac {m ν : Measure Y} [IsLocallyFiniteMeasure m]
    {T : Set Y} (hdesc : ∀ y ∈ T, DescendantsAt m ν y) :
    m.restrict T ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [Measure.restrict_apply hA, measure_eq_zero_iff_ae_notMem]
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet m hA.compl]
    with y hy
  rintro ⟨hyA, hyT⟩
  rw [indicator_of_notMem (show y ∉ Aᶜ from not_not.mpr hyA)] at hy
  obtain ⟨p, q, C, r, f, hpq, hC, hr, hf⟩ := hdesc y hyT
  have hq : 0 < 1 / q := div_pos one_pos hpq.symm.pos
  have hlim := ENNReal.Tendsto.const_mul (a := C)
    ((hy.comp hr).ennrpow_const (1 / q)) (Or.inr hC)
  rw [ENNReal.zero_rpow_of_pos hq, mul_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨hfn, hac, hmass, hLp⟩ := hf n
  have hvol := mass_le_relative_volume (A := Aᶜ ∩ closedBall y (r n)) hpq hfn
    (hA.compl.inter measurableSet_closedBall) hLp
  conv_lhs at hvol => rw [inter_comm, ← diff_eq, measure_diff_null (hac hnull), hmass]
  exact hn.not_ge hvol

end ConformalFibres
