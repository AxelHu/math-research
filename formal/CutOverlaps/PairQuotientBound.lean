import CutOverlaps.PairQuotientBasis
import CutOverlaps.PairCurveBalls
import CutOverlaps.QuotientLower
import CutOverlaps.QuotientCentred
import CutOverlaps.PastBadMeasure

/-! Projection along one direction can lose at most one unit of
dimension. This needs the exact dimensions of the two measures,
but no invariance of the line. The uniform heavy-centre estimate
already includes the cost of the missing coordinate. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

open Phase
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem projected_limit (u : Axis (Fin 2)) {E t : ℝ}
    (proj : Ball.Exact (p.law.map (sight q.clock q.bounded u.val)) E) (lt : E < t) :
    Tendsto (fun k => p.law.real (heavy p q.clock q.bounded u k t)ᶜ) atTop (𝓝 0) := by
  let X := sight q.clock q.bounded u.val
  have mx : Measurable X := visible _ _ _
  have mp : MeasurePreserving X p.law (p.law.map X) := ⟨mx,rfl⟩
  letI := Measure.isProbabilityMeasure_map (μ := p.law) mx.aemeasurable
  have live : ∀ᵐ z ∂(p.law.map X), z ∈ (p.law.map X).support := Measure.support_mem_ae
  have dp : 0 < Past.diameter (Fin 2) := by
    unfold Past.diameter
    have := extent_nn (Fin 2)
    positivity
  apply rare_events p.law (fun k => (measurable_heavy p q.clock q.bounded u k t).compl)
  filter_upwards [mp.quasiMeasurePreserving.ae live,radius_info p.law X mx proj dp]
    with x hx lim
  filter_upwards [lim.eventually_lt_const lt,eventually_gt_atTop 0] with k hk pk
  apply not_not.mpr
  change tolerance (t*k) < localMass p.law X (Past.diameter (Fin 2) * period k) x
  rw [local_map p.law X mx]
  have pos := (Measure.mem_support_iff_forall _).mp hx _
    (Metric.ball_mem_nhds _ (mul_pos dp (period_pos k)))
  have live' : 0 < (p.law.map X).real (Metric.ball (X x) (Past.diameter (Fin 2) * period k)) :=
    ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  by_contra! le
  have order := (Ball.order live' (tolerance_pos _)).mpr le
  rw [Angles.bits_tolerance] at order
  exact ((div_lt_iff₀ (show 0 < (k:ℝ) by positivity)).mp hk).not_ge order

theorem projected_bound (rank : finrank ℝ V = 1) {D E : ℝ}
    (dim : Ball.Exact (q.image p) D)
    (proj : Ball.Exact ((q.image p).map (perpendicular V)) E) : D ≤ 1 + E := by
  obtain ⟨u,rfl⟩ := unit_span rank
  have view : Ball.Exact (p.law.map (sight q.clock q.bounded u.val)) E := by
    unfold sight
    rw [line_projection u]
    unfold image Natural.image at proj
    rw [Measure.map_map (perpendicular _).continuous.measurable
      (Natural.measurable q.clock q.bounded)] at proj
    exact proj
  by_contra! gt
  obtain ⟨t,lo,hi⟩ := exists_between (show E < D - 1 by linarith only [gt])
  have rare := q.projected_limit p u view lo
  have half : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨k,h₁,h₂⟩ := ((uniform_lower p q.clock q.bounded dim t hi _ half).and
    (rare.eventually_lt_const half)).exists
  rw [probReal_compl_eq_one_sub (measurable_heavy p q.clock q.bounded u k t)] at h₂
  linarith only [h₁ u,h₂]

end CutOverlaps.History.Sim.Frame