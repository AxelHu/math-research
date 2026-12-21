import CutOverlaps.TinyCharge
import CutOverlaps.HeavyCover

/-! For a law satisfying the dyadic limit, every set of
positive mass has dimension at least the exponent. The Borel
set of centers satisfying the limit attains this lower bound. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CutOverlaps.Ball
open Phase

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {D : ℝ}

theorem dimension_upper :
    dimH {x | Dyadic μ D x} ≤ ENNReal.ofReal D := by
  by_contra! bad
  obtain ⟨d,low,high⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp bad
  have large : D < (d:ℝ) := by
    by_contra! le
    have cmp := ENNReal.ofReal_le_ofReal le
    rw [ENNReal.ofReal_coe_nnreal] at cmp
    exact low.not_ge cmp
  let E := fun N : ℕ => {x : X | ∀ n ≥ N, (period n)^(d:ℝ) ≤
    μ.real (Metric.ball x (period (n+2)))}
  have cover : {x | Dyadic μ D x} ⊆ ⋃ N, E N := by
    intro x hx
    exact mem_iUnion.mpr (eventually_atTop.1 (Dyadic.heavy hx large))
  apply high.not_ge
  refine (dimH_mono cover).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun N => dimH_le_of_hausdorffMeasure_ne_top ?_
  exact ((heavy_cover d.property N (E := E N) (μ := μ) (fun n le x hx => hx n le)).trans_lt
    ENNReal.one_lt_top).ne

variable [SecondCountableTopology X]

theorem absolute {d : ℝ} (hd : 0 ≤ d) (below : d < D)
    (typical : ∀ᵐ x ∂μ, Dyadic μ D x) : μ ≪ μH[d] := by
  let E := fun N : ℕ => {x : X | ∀ n ≥ N, μ.real (Metric.ball x (period n)) ≤ (period (n+2))^d}
  have meas (N : ℕ) : MeasurableSet (E N) := by
    simp only [E,setOf_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_mass μ _) measurable_const
  intro S zero
  have small (N : ℕ) : μ (S ∩ E N) = 0 := by
    rw [←Measure.restrict_apply' (meas N)]
    exact le_antisymm ((charge_measure hd N (meas N) (μ := μ)
      (fun n le x hx => hx n le) S).trans_eq zero) bot_le
  have null := measure_iUnion_null small
  apply measure_mono_null_ae _ null
  filter_upwards [typical] with x hx
  intro hit
  obtain ⟨N,all⟩ := eventually_atTop.1 (hx.tiny below)
  exact mem_iUnion.mpr ⟨N,hit,all⟩

theorem dimension_lower (typical : ∀ᵐ x ∂μ, Dyadic μ D x) {S : Set X} (live : μ S ≠ 0) :
    ENNReal.ofReal D ≤ dimH S := by
  by_contra! bad
  obtain ⟨d,low,high⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp bad
  have small : (d:ℝ) < D := by
    by_contra! le
    have cmp := ENNReal.ofReal_le_ofReal le
    rw [ENNReal.ofReal_coe_nnreal] at cmp
    exact high.not_ge cmp
  exact live (measure_zero_of_dimH_lt (absolute d.property small typical) low)

theorem support_dimension (typical : ∀ᵐ x ∂μ, Dyadic μ D x) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ dimH E = ENNReal.ofReal D := by
  let E := {x | Dyadic μ D x}
  have full : μ Eᶜ = 0 := ae_iff.mp typical
  have live : μ E ≠ 0 := by
    intro h
    have nul := measure_union_null h full
    rw [union_compl_self,measure_univ] at nul
    exact one_ne_zero nul
  exact ⟨E,measurable_dyadic _ _,full,le_antisymm dimension_upper (dimension_lower typical live)⟩

end CutOverlaps.Ball
