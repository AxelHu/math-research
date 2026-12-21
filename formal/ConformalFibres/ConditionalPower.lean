import ConformalFibres.Rates
import ConformalFibres.Along

/-! Conditional lower local dimension from scaled Lp bounds at the cuts.
The exponent D denotes the output dimension in this module. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
  {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → X} {F : X → Y}
  {m : Measure Y} {p q : ℝ} {r B M C S : ℝ≥0∞} {R : ℕ → ℝ≥0∞} {t : ℝ≥0}

theorem conditional_local_power
    (d : ∀ j : ℕ, StopLevel P π F m p (r ^ j) (R j) (C * B ^ j))
    (hπ : Measurable π) (hF : Measurable F)
    {h : Y → ℝ≥0∞} (hh : Measurable h) (hout : (P.map π).map F = m.withDensity h)
    (hpq : p.HolderConjugate q) (hr : 0 < r) (hr' : r < 1)
    (hC : C ≠ ∞) (hM : M ≠ 0) (hfin : M ≠ ∞)
    (hsum : B * (M⁻¹) ^ (1 / q) < 1) (hcost : M * S < r ^ (t : ℝ))
    (hsrc : ∀ᵐ x ∂P.map π, ∀ᶠ j : ℕ in atTop, P.map π (closedEBall x (R j)) ≤ S ^ j) :
    ∀ᵐ y ∂(P.map π).map F, LocalPower (condDistrib id F (P.map π) y) t := by
  have htail := ae_stopped_mass d hπ hF hh hout (M := fun j => M ^ j)
    (ENNReal.pow_ne_zero hM) (fun _ => ENNReal.pow_ne_top hfin)
    hpq (power_sum hC hsum)
  filter_upwards [ae_disintegrate_source hF (htail.and hsrc),
    ae_disintegrate_graph hF, ae_density_bounds hh hout] with y hy hgraph hdens
  unfold LocalPower
  filter_upwards [hy, hgraph] with x hx hxy
  apply all_small_radii (r := fun n => r ^ n) (ENNReal.pow_pos hr)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr')
  filter_upwards [hx.1, hx.2, next_scale_budget hr hr' hcost hdens.1]
    with j hj hsource hj'
  rw [hxy] at hj
  apply (ENNReal.mul_le_mul_iff_right hdens.1 hdens.2).mp
  exact hj.trans ((mul_le_mul_right hsource _).trans hj')

/-- If the output has dimension D, a lossless cut norm is of order
r^(-j D/q), where q is the conjugate exponent of p. The theorem gives
each strictly subcritical local exponent of the actual posterior. -/
theorem conditional_dimension_lower {D s : ℝ}
    (d : ∀ j : ℕ, StopLevel P π F m p (r ^ j) (R j)
      (C * (r ^ (-D * (1 / q))) ^ j))
    (hπ : Measurable π) (hF : Measurable F)
    {h : Y → ℝ≥0∞} (hh : Measurable h) (hout : (P.map π).map F = m.withDensity h)
    (hpq : p.HolderConjugate q) (hr : 0 < r) (hr' : r < 1)
    (hC : C ≠ ∞) (ht : (t : ℝ) < s - D)
    (hsrc : ∀ b : ℝ, b < s → ∀ᵐ x ∂P.map π,
      ∀ᶠ j : ℕ in atTop, P.map π (closedEBall x (R j)) ≤ (r ^ b) ^ j) :
    ∀ᵐ y ∂(P.map π).map F, LocalPower (condDistrib id F (P.map π) y) t := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show D < s - (t : ℝ) by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between (show (t : ℝ) + a < s by linarith)
  have hrate := rates_for_exponents (t := t) (s := b) hr hr'
    (div_pos one_pos hpq.symm.pos) ha (by linarith)
  have hf : r ≠ ∞ := (hr'.trans ENNReal.one_lt_top).ne
  have hpow : r ^ (-a) ≠ 0 := (ENNReal.rpow_pos hr hf).ne'
  have hpow' : r ^ (-a) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hr.ne' hf
  exact conditional_local_power d hπ hF hh hout hpq hr hr' hC hpow hpow'
    hrate.1 hrate.2 (hsrc b hb')

end ConformalFibres
