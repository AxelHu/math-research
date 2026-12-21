import ConformalFibres.StopLevel

/-! Summing the one-cut inequalities and passing from the source law
to regular conditional probabilities on its fibres. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
  {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → X} {F : X → Y}
  {m : Measure Y} {p q : ℝ} {r R B M : ℕ → ℝ≥0∞}

theorem ae_stopped_mass (d : ∀ j, StopLevel P π F m p (r j) (R j) (B j))
    (hπ : Measurable π) (hF : Measurable F)
    {h : Y → ℝ≥0∞} (hh : Measurable h) (hout : (P.map π).map F = m.withDensity h)
    (hM : ∀ j, M j ≠ 0) (hfin : ∀ j, M j ≠ ∞) (hpq : p.HolderConjugate q)
    (hsum : (∑' j, B j * (M j)⁻¹ ^ (1 / q)) ≠ ∞) :
    ∀ᵐ x ∂P.map π, ∀ᶠ j in atTop,
      h (F x) * condDistrib id F (P.map π) (F x) (closedEBall x (r j)) ≤
        M j * P.map π (closedEBall x (R j)) := by
  have hs : (∑' j, P.map π ((d j).bad h (M j))) ≠ ∞ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum
      (fun j => (d j).bad_mass hπ hF hh hout (hM j) (hfin j) hpq))
  filter_upwards [ae_eventually_notMem hs] with x hx
  filter_upwards [hx] with j hj
  exact (d j).outside_bad hj

omit [MetricSpace X] [BorelSpace X] in
theorem ae_disintegrate_source {σ : Measure X} [IsFiniteMeasure σ]
    (hF : Measurable F) {p₀ : X → Prop} (h : ∀ᵐ x ∂σ, p₀ x) :
    ∀ᵐ y ∂σ.map F, ∀ᵐ x ∂condDistrib id F σ y, p₀ x := by
  apply Measure.ae_ae_of_ae_comp
  rw [condDistrib_comp_map hF.aemeasurable aemeasurable_id, Measure.map_id]
  exact h

omit [MetricSpace X] [BorelSpace X] in
theorem ae_disintegrate_graph [MeasurableEq Y] {σ : Measure X} [IsFiniteMeasure σ]
    (hF : Measurable F) :
    ∀ᵐ y ∂σ.map F, ∀ᵐ x ∂condDistrib id F σ y, F x = y := by
  apply Measure.ae_ae_of_ae_compProd (p := fun z : Y × X => F z.2 = z.1)
  rw [compProd_map_condDistrib aemeasurable_id]
  apply (ae_map_iff (μ := σ) (p := fun z : Y × X => F z.2 = z.1)
    (hF.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst)).mpr
  exact Eventually.of_forall (fun _ => rfl)

theorem ae_density_bounds {ν : Measure Y} [IsFiniteMeasure ν] {h : Y → ℝ≥0∞}
    (hh : Measurable h) (hout : ν = m.withDensity h) :
    ∀ᵐ y ∂ν, h y ≠ 0 ∧ h y ≠ ∞ := by
  have hzero : ν {y | h y = 0} = 0 := by
    have hs : MeasurableSet {y | h y = 0} := hh (measurableSet_singleton 0)
    rw [hout, withDensity_apply h hs, setLIntegral_eq_zero_iff hs hh]
    exact Eventually.of_forall fun _ hy => hy
  have hint : (∫⁻ y, h y ∂m) ≠ ∞ := by
    have hu := measure_ne_top ν univ
    rwa [hout, withDensity_apply h MeasurableSet.univ, Measure.restrict_univ] at hu
  have hac : ν ≪ m := hout.le.absolutelyContinuous.trans
    (withDensity_absolutelyContinuous m h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero,
    (ae_lt_top hh hint).filter_mono hac.ae_le] with y hy hy'
  exact ⟨hy, hy'.ne⟩

end ConformalFibres
