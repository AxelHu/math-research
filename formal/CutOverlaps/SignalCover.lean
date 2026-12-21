import CutOverlaps.BandMass

/-! Normalize separately on each report row and pack the
conditional balls. Their covers require no ambient dimension
or doubling bound. Null report rows are declared light. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Signal
open Cells Components

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X R : Cells Ω} {F : Ω → M} {r ε : ℝ}

theorem cover (known : Knows X F) (pr : 0 < r) (pe : 0 < ε) (V : Set Ω) :
    ∃ T : Finset M, T.card ≤ ⌊1/ε⌋₊ ∧
      ∀ x, R.atPoint x = V → x ∉ light μ R F r ε → F x ∈ ⋃ z ∈ T, Metric.ball z (2*r) := by
  by_cases real : V ∈ R.parts
  · have mV := R.part_meas real
    rcases (measureReal_nonneg (μ := μ) (s := V)).eq_or_lt with null|pos
    · refine ⟨∅,by simp,?_⟩
      intro x hx good
      apply False.elim
      apply good
      simp only [light,mem_setOf_eq,hx,←null,zero_mul]
      exact (measureReal_mono inter_subset_left).trans_eq null.symm
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    have mF : Measurable F := fun B _ => known.side B
    let ρ := ProbabilityTheory.cond μ V
    letI : IsProbabilityMeasure ρ := Grid.conditioned_prob pos
    letI : IsProbabilityMeasure (ρ.map F) := Measure.isProbabilityMeasure_map mF.aemeasurable
    let Z := {z | ε ≤ (ρ.map F).real (Metric.ball z r)}
    have mass : ∀ z ∈ Z, ε ≤ (ρ.map F).real (Metric.ball z r) := fun _ h => h
    obtain ⟨T,pack,all⟩ := Ball.packing_cover pr pe mass
    refine ⟨T,Ball.packing_bound pack pe mass,?_⟩
    intro x hx good
    apply all
    change ε ≤ (ρ.map F).real (Metric.ball (F x) r)
    rw [measureReal_def,Measure.map_apply mF Metric.isOpen_ball.measurableSet]
    change ε ≤ (ProbabilityTheory.cond μ V).real (near F r x)
    rw [Grid.conditional_real μ mV,le_div_iff₀ pos,mul_comm]
    simp only [light,mem_setOf_eq,hx] at good
    exact (lt_of_not_ge good).le
  refine ⟨∅,by simp,?_⟩
  intro x hx _
  exact False.elim (real (R.finite.mem_toFinset.mpr ⟨x,hx⟩))

def center (r : ℝ) (T : Finset M) (z : M) :=
  if h : ∃ y ∈ T, z ∈ Metric.ball y (2*r) then h.choose else z

omit [MeasurableSpace Ω] in
theorem center_spec {T : Finset M} {z : M} (h : z ∈ ⋃ y ∈ T, Metric.ball y (2*r)) :
    center r T z ∈ T ∧ dist z (center r T z) < 2*r := by
  have hit : ∃ y ∈ T, z ∈ Metric.ball y (2*r) := by
    obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp h
    exact ⟨y,hy,hz⟩
  rw [center,dif_pos hit]
  exact hit.choose_spec

end CutOverlaps.Signal
