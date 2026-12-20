import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite measures on a compact support. The same free ultrafilter
serves all time coordinates, including those with zero mass. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Weak

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

abbrev along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

theorem late : along ≤ atTop := Ultrafilter.of_le _

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E]

theorem limit {K : Set E} (hK : IsCompact K) (C : ℝ≥0) (f : ℕ → FiniteMeasure E)
    (h : ∀ n, (f n).mass ≤ C ∧ (f n) Kᶜ = 0) :
    ∃ μ : FiniteMeasure E, μ Kᶜ = 0 ∧ Tendsto f along (𝓝 μ) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have c := isCompact_setOf_finiteMeasure_le_of_isCompact C hK
  have m : {μ : FiniteMeasure E | μ.mass ≤ C ∧ μ Kᶜ = 0} ∈ F.map f :=
    show ∀ᶠ i in along, (f i).mass ≤ C ∧ (f i) Kᶜ = 0 from Eventually.of_forall h
  obtain ⟨a,p,l⟩ := c.ultrafilter_le_nhds' (F.map f) m
  exact ⟨a,p.2,l⟩

variable [HasOuterApproxClosed E]
variable {μ ν : FiniteMeasure E} {f g : ℕ → FiniteMeasure E} {F : Filter ℕ} [F.NeBot]

omit [T2Space E] [HasOuterApproxClosed E] [F.NeBot] in
theorem total (h : Tendsto f F (𝓝 μ)) :
    Tendsto (fun n => (f n : Measure E) univ) F (𝓝 ((μ : Measure E) univ)) := by
  simp only [← FiniteMeasure.ennreal_mass]
  exact ENNReal.continuous_coe.continuousAt.tendsto.comp h.mass

omit [T2Space E] in
theorem open_bound (h : Tendsto f F (𝓝 μ)) {V : Set E} (o : IsOpen V)
    {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (t : Tendsto a F (𝓝 b))
    (e : ∀ᶠ i in F, (f i : Measure E) V ≤ a i) :
    (μ : Measure E) V ≤ b := by
  have c := FiniteMeasure.limsup_measure_closed_le_of_tendsto h o.isClosed_compl
  obtain ⟨d,_,bounds,conv⟩ := exists_seq_strictAnti_tendsto' (measure_lt_top (μ : Measure E) Vᶜ)
  apply ENNReal.le_of_add_le_add_right (measure_ne_top (μ : Measure E) Vᶜ)
  rw [measure_add_measure_compl o.measurableSet]
  refine ge_of_tendsto' (conv.const_add b) fun j => ?_
  apply le_of_tendsto_of_tendsto (total h) (t.add_const (d j))
  filter_upwards [e,eventually_lt_of_limsup_lt (c.trans_lt (bounds j).1)] with n u v
  rw [← measure_add_measure_compl o.measurableSet]
  exact add_le_add u v.le

theorem dominated (h : Tendsto f F (𝓝 μ)) (l : Tendsto g F (𝓝 ν))
    (a : ∀ n, (f n : Measure E) ≤ (g n : Measure E)) [InnerRegular (μ : Measure E)] :
    (μ : Measure E) ≤ (ν : Measure E) := by
  refine Measure.le_iff.mpr fun s m => ?_
  rw [m.measure_eq_iSup_isCompact (μ : Measure E)]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun c => ?_
  refine le_trans ?_ (measure_mono sub)
  have v := HasOuterApproxClosed.tendsto_lintegral_apprSeq c.isClosed (ν : Measure E)
  refine ge_of_tendsto' v fun j => ?_
  refine (HasOuterApproxClosed.measure_le_lintegral c.isClosed (μ : Measure E) j).trans ?_
  apply le_of_tendsto_of_tendsto
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h (c.isClosed.apprSeq j))
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp l (c.isClosed.apprSeq j))
  exact Eventually.of_forall fun n => lintegral_mono' (a n) le_rfl

end SliceOscillations.Scalars.Weak
