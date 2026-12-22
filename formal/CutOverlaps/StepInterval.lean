import CutOverlaps.LineReduction
import CutOverlaps.LineBernoulli
import CutOverlaps.StepIncrements
import CutOverlaps.HistoryAlternative
import CutOverlaps.PairProjective

/-! The dimension formula on the original interval. Both geometric
alternatives use the same finite-angle estimate and the original
product labels. No analytic continuation or chart is part of the input. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components Lift Geometric Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}

theorem interval_target (f : A → ℝ → ℝ) : Target f := by
  apply reduction
  intro sys moves nc
  have inter : (interior segment).Nonempty := by
    rw [segment,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  obtain ⟨r,e,_⟩ := real_enclosure (I := segment) isCompact_Icc (convex_Icc 0 1)
    inter sys.forward sys.analytic sys.slope isOpen_univ (subset_univ _)
  obtain ⟨g,T,alt⟩ := History.alternative r e isCompact_Icc (convex_Icc 0 1)
    inter sys.forward moves
  refine ⟨r,e,?_⟩
  intro p hp _ thin gap
  have angles := sys.finiteAngles moves nc p hp r
  refine ⟨angles, fun _ => ?_⟩
  rcases alt with proj | close
  · exact (gap.ne' (e.chart_equality T proj isCompact_Icc inter sys.forward moves
      p hp thin angles)).elim
  exact close

theorem Interval.stationary (sys : Interval f)
    (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive) : Conclusion f p :=
  interval_target f sys moves p hp

theorem Interval.independent (sys : Interval f)
    (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (ν : Measure A) [IsProbabilityMeasure ν] (positive : ∀ a, 0 < ν.real {a}) :
    Conclusion f (bernoulli ν) :=
  independent_of_target ν positive sys moves (interval_target f)

end CutOverlaps.Line
