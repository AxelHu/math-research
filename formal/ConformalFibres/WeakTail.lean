import ConformalFibres.Disintegration
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A posterior estimate avoiding any bound on the multiplicity of stopped
images. Markov is applied once to each enlarged piece, before sampling a
point from its own cylinder. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] {σ : Measure X} [IsFiniteMeasure σ]
  {m : Measure Y} {F : X → Y} {h : Y → ℝ≥0∞}

def highOutput (σ : Measure X) [IsFiniteMeasure σ] (F : X → Y)
    (h : Y → ℝ≥0∞) (E : Set X) (M : ℝ≥0∞) : Set Y :=
  {y | M * σ E ≤ h y * condDistrib id F σ y E}

theorem measurable_highOutput {E : Set X} (hE : IsOpen E)
    (hh : Measurable h) (M : ℝ≥0∞) :
    MeasurableSet (highOutput σ F h E M) :=
  measurableSet_le measurable_const (hh.mul (Kernel.measurable_coe _ hE.measurableSet))

theorem posterior_integral {E : Set X} (hE : IsOpen E) (hF : Measurable F)
    (hh : Measurable h) (hout : σ.map F = m.withDensity h) :
    (∫⁻ y, h y * condDistrib id F σ y E ∂m) = σ E := by
  have hκ := condDistrib_open σ hF
  have hmeas := hκ.measurable E hE
  have heq := congrArg (fun ν : Measure Y => ν univ) (hκ.restrict_map E hE)
  dsimp only at heq
  rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hout, lintegral_withDensity_eq_lintegral_mul m hh hmeas] at heq
  exact heq.symm

theorem highOutput_volume {E : Set X} (hE : IsOpen E) (hpos : σ E ≠ 0)
    (hF : Measurable F) (hh : Measurable h) (hout : σ.map F = m.withDensity h)
    {M : ℝ≥0∞} (hM : M ≠ 0) (hfin : M ≠ ∞) :
    m (highOutput σ F h E M) ≤ M⁻¹ := by
  have hmeas := hh.mul (Kernel.measurable_coe (condDistrib id F σ) hE.measurableSet)
  have hbound := mul_meas_ge_le_lintegral (μ := m) hmeas (M * σ E)
  rw [posterior_integral hE hF hh hout] at hbound
  apply (ENNReal.mul_le_mul_iff_right hM hfin).mp
  rw [ENNReal.mul_inv_cancel hM hfin]
  apply (ENNReal.mul_le_mul_iff_right hpos (measure_ne_top _ _)).mp
  rw [mul_one, ← mul_assoc, mul_comm (σ E) M]
  exact hbound

/-- Sampling from one cylinder only requires the Lp norm of that cylinder's
normalized density. The larger set that defines the bad outputs can depend
on the cylinder. -/
theorem highOutput_mass {E : Set X} (hE : IsOpen E) (hpos : σ E ≠ 0)
    (hF : Measurable F) (hh : Measurable h) (hout : σ.map F = m.withDensity h)
    {M : ℝ≥0∞} (hM : M ≠ 0) (hfin : M ≠ ∞)
    {p q : ℝ} (hpq : p.HolderConjugate q) {g : Y → ℝ≥0∞} (hg : Measurable g)
    {B : ℝ≥0∞} (hLp : (∫⁻ y, g y ^ p ∂m) ^ (1 / p) ≤ B) :
    m.withDensity g (highOutput σ F h E M) ≤ B * (M⁻¹) ^ (1 / q) := by
  refine (mass_le_volume hpq hg (measurable_highOutput hE hh M)).trans ?_
  exact mul_le_mul' hLp (ENNReal.rpow_le_rpow
    (highOutput_volume hE hpos hF hh hout hM hfin)
    (div_pos one_pos hpq.symm.pos).le)

end ConformalFibres
