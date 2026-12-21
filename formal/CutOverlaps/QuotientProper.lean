import CutOverlaps.QuotientExponent

/-! The full subspace requires only the ambient strict inequality.
Its quotient is a point. We also record that the lower bound on
the dimension follows from exact dimensionality itself. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

open Module Topology

omit [MeasurableSingletonClass A] [Nonempty A] [Fintype A] in
theorem point_quotient (μ : Measure (Space K)) [IsProbabilityMeasure μ] :
    Ball.Exact (μ.map (perpendicular ⊤)) 0 := by
  have eq : (perpendicular (⊤ : Plane K) : Space K → Space K) = fun _ => 0 :=
    funext fun _ => kills _ (Submodule.mem_top)
  rw [eq,Measure.map_const,measure_univ,one_smul,Ball.Exact,ae_dirac_eq]
  apply Filter.eventually_pure.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : (0:Space K) ∈ Metric.ball 0 t := Metric.mem_ball_self ht
  simp [measureReal_def,Measure.dirac_apply',Metric.isOpen_ball.measurableSet,h]

def properGap (μ : Measure (Space K)) (s : A → RatioMark K) (D : ℝ) :=
  ∀ V : Plane K, V ≠ ⊥ → V ≠ ⊤ → invariant s V →
    ∃ E : ℝ, D < (finrank ℝ V:ℝ) + E ∧ Ball.Exact (μ.map (perpendicular V)) E

omit [MeasurableSingletonClass A] [Nonempty A] [Fintype A] [MeasurableSpace A] in
theorem properGap.all {μ : Measure (Space K)} [IsProbabilityMeasure μ] {D : ℝ}
    (h : properGap μ s D) (ambient : D < Fintype.card K) :
    imageGap μ s D := by
  intro V ne inv
  by_cases full : V = ⊤
  · subst V
    refine ⟨0,?_,point_quotient μ⟩
    rw [add_zero,finrank_top,finrank_euclideanSpace]
    exact ambient
  exact h V ne full inv

theorem dimension_nonnegative {D : ℝ} (dim : Ball.Exact (Natural.image r norm p) D) :
    0 ≤ D := by
  obtain ⟨x,hx⟩ := (radius_info p.law (Natural.code r norm)
    (Natural.measurable r norm) dim (show (0:ℝ) < 1 from zero_lt_one)).exists
  letI : IsProbabilityMeasure (p.law.map (Natural.code r norm)) :=
    Measure.isProbabilityMeasure_map (Natural.measurable r norm).aemeasurable
  apply ge_of_tendsto hx
  filter_upwards with k
  exact div_nonneg (bits_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)) (Nat.cast_nonneg _)

end CutOverlaps.Dictionary.Past.Quotient
