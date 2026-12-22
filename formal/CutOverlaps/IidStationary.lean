import CutOverlaps.IidExpectation

/-! Existence and uniqueness in the invariant-measure formulation
of the independent-letter corollary. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

variable [Nonempty A] {f : A → ℝ → ℝ} (sys : Interval f)
    (μ : Measure segment) [IsProbabilityMeasure μ]

theorem code_step (w : Path A) :
    code sys w = action sys (w 0) (code sys (shift 1 w)) := by
  apply Subtype.ext
  have h := (converge sys ⟨0,origin⟩ w).comp (tendsto_add_atTop_nat 1)
  have k := ((sys.analytic (w 0) _ (inside sys (shift 1 w))).continuousAt.tendsto).comp
    (converge sys ⟨0,origin⟩ (shift 1 w))
  refine tendsto_nhds_unique h (k.congr' (Eventually.of_forall fun n => ?_))
  change f (w 0) (composeMaps f n (shift 1 w) 0) = composeMaps f (n+1) w 0
  rw [compose_first]
  rfl

theorem invariant (meas : Measurable (point f)) :
    Invariant ν sys ((independent ν).map (code sys)) := by
  let law := (independent ν).map (code sys)
  letI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
    (measurable_code sys meas).aemeasurable
  letI (a : A) : IsFiniteMeasure (ν {a} • law.map (action sys a)) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top ν _) (measure_lt_top _ _)
  change law = ∑ i, ν {i} • law.map (action sys i)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  have ok (i : A) (_ : i ∈ Finset.univ) : Integrable (fun x => h x)
      (ν {i} • law.map (action sys i)) :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := mean ν sys meas (fun i x => h (action sys i x))
    (fun i => h.continuous.comp (continuous_action sys i))
  simp only [← code_step] at e
  unfold law
  rw [integral_map_of_stronglyMeasurable (measurable_code sys meas)
    h.continuous.stronglyMeasurable,e,integral_finset_sum_measure ok]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,integral_map_of_stronglyMeasurable
    (continuous_action sys i).measurable h.continuous.stronglyMeasurable]
  rfl

theorem unique (meas : Measurable (point f)) :
    ∃! μ : Measure segment, IsProbabilityMeasure μ ∧ Invariant ν sys μ := by
  refine ⟨(independent ν).map (code sys),⟨Measure.isProbabilityMeasure_map
    (measurable_code sys meas).aemeasurable,invariant ν sys meas⟩,?_⟩
  rintro μ ⟨prob,fixed⟩
  exact (law_code ν sys μ fixed meas).symm

end CutOverlaps.Line.Iid
