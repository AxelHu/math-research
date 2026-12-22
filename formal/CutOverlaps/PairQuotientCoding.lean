import CutOverlaps.PairQuotientLabels
import CutOverlaps.PairQuotientBasis
import CutOverlaps.PairCurveBalls

/-! Orthogonal projection of the planar coded law is a similarity
image of the interval law, including in the point case. Word rates,
the Lyapunov exponent and both dimensions are transported explicitly. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

variable (u : Axis (Fin 2))

include real in
theorem scalar_word (n : ℕ) (w : Path A) (x : Space (Fin 2)) :
    scalar u (multiply q.letter n w x) = composeMaps (q.line u) n w (scalar u x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change scalar u (multiply q.letter n w (q.letter (w n) x)) = _
    rw [ih,q.real_action real,q.scalar_affine]
    rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include real in
theorem scalar_point (w : Path A) :
    scalar u (Natural.code q.clock q.bounded w) = Line.point (q.line u) w := by
  have sys := q.line_interval real u
  obtain ⟨r,_,_⟩ := Realized.unit_intrinsic sys.forward sys.analytic sys.slope
  have on : (1/2:ℝ) ∈ Line.segment := by norm_num [Line.segment,mem_Icc]
  have cont : Continuous (scalar u) := by unfold scalar; fun_prop
  have lim := cont.continuousAt.tendsto.comp (Natural.tends q.clock q.bounded w)
  rw [Line.point_eq r]
  apply tendsto_nhds_unique lim
  refine (Line.prefix_limit r _ on w).congr' (Eventually.of_forall ?_)
  intro n
  change composeMaps (q.line u) n w (1/2) = scalar u (multiply q.letter n w 0)
  rw [q.scalar_word real]
  simp [scalar]

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
include real in
theorem scalar_exponent : Line.exponent (q.line u) p = Natural.chi p q.marker := by
  unfold Line.exponent
  simp only [q.line_derivative,q.norm_factor real]
  rfl

include real in
theorem projected_exact (rank : finrank ℝ V = 1) (hp : p.Positive) :
    Ball.Exact ((q.image p).map (perpendicular V))
      (min 1 (q.quotientRate p V / Natural.chi p q.marker)) := by
  obtain ⟨axis,view⟩ := unit_project rank
  have result : Line.Conclusion (q.line axis) p :=
    Line.affine q.factor (q.offset axis) (q.line_maps real axis) (q.line_size real) p hp
  obtain ⟨_,meas,pos,R,rate,dim⟩ := result
  have eq := tendsto_nhds_unique rate (q.quotient_rate axis view p)
  rw [eq,q.scalar_exponent real] at dim
  rw [q.scalar_exponent real] at pos
  let Y := (perpendicular V) ∘ Natural.code q.clock q.bounded
  have my : Measurable Y :=
    (perpendicular V).continuous.measurable.comp (Natural.measurable q.clock q.bounded)
  have law : (q.image p).map (perpendicular V) = p.law.map Y :=
    Measure.map_map (perpendicular V).continuous.measurable (Natural.measurable q.clock q.bounded)
  have point (w : Path A) : Y w = liftScalar axis (Line.point (q.line axis) w) := by
    rw [←q.scalar_point real,lift_scalar]
    exact view _
  rw [law]
  refine (Curve.transport meas my (by norm_num : (0:ℝ) < 2) ?_ ?_
    (le_min zero_le_one (div_nonneg (q.quotient_nn p V) pos.le)) dim.pointwise).pointwise
  · intro x y
    rw [point,point,lift_dist]
  intro x y
  rw [point,point,lift_dist]
  linarith only [dist_nonneg (x := Line.point (q.line axis) y) (y := Line.point (q.line axis) x)]

end CutOverlaps.History.Sim.Frame