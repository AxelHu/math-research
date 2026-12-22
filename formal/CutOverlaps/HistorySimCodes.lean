import CutOverlaps.HistorySimAction
import CutOverlaps.PairCurveCoding

/-! The common affine coding on the plane, its actual map labels
on any nonempty open set, and its logarithmic exponent. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
namespace Frame
variable {A : Type*} (q : Frame A)

theorem labels [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {U : Set ℂ} (op : IsOpen U) (live : U.Nonempty) (n : ℕ) :
    productLabel q.letter n = originalLabel q.map U n := by
  apply Cells.ext
  intro w
  ext v
  rw [product_eq,original_eq]
  constructor
  · intro eq z _
    apply embed.injective
    rw [←q.product,←q.product,eq]
  intro eq
  have hol (x : Path A) : AnalyticOnNhd ℂ (composeMaps q.map n x) univ := by
    clear eq
    induction n with
    | zero => exact fun _ _ => analyticAt_id
    | succ n ih =>
      intro z _
      have letter : AnalyticAt ℂ (q.map (x n)) z :=
        (analyticAt_const.mul analyticAt_id).add analyticAt_const
      exact (ih _ (mem_univ _)).comp letter
  obtain ⟨z,hz⟩ := live
  have agree := (hol v).eqOn_of_preconnected_of_eventuallyEq (hol w) isPreconnected_univ
    (mem_univ z) ((op.eventually_mem hz).mono fun _ h => eq h)
  funext y
  obtain ⟨u,rfl⟩ := embed.surjective y
  rw [q.product,q.product,agree (mem_univ u)]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem time (o : ℂ) (p : Process A) :
    originalExponent q.map o p = Natural.chi p q.marker := by
  unfold originalExponent originalSpeed
  simp only [q.derivative]
  rfl

omit [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem starts (w : Path A) (z : ℂ) :
    Tendsto (fun n : ℕ => embed (composeMaps q.map n w z)) atTop
      (𝓝 (Natural.code q.clock q.bounded w)) := by
  have small := (tendsto_nhdsWithin_iff.mp (Natural.shrinks q.clock w)).1.mul_const
    (dist (embed z) 0)
  rw [zero_mul] at small
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have close := Metric.tendsto_nhds.mp (Natural.tends q.clock q.bounded w) _ (half_pos pos)
  filter_upwards [close,small.eventually_lt_const (half_pos pos)] with n hn near
  refine (dist_triangle _ (Natural.B q.marker q.translation n w) _).trans_lt ?_
  refine (add_lt_add ?_ hn).trans_eq (add_halves ε)
  change dist _ (multiply q.letter n w 0) < _
  rw [←q.product,letter,Affine.action,Affine.action,dist_add_left,←RatioMark.act_word,
    (multiply q.marker n w).metric]
  exact (mul_le_mul_of_nonneg_right (Natural.ratio _ _) dist_nonneg).trans_lt near

omit [MeasurableSingletonClass A] in
theorem read (w : Path A) {U : Set ℂ} {o : ℂ} (ho : o ∈ U) (u : Curve.Coding U q.map o) :
    Natural.code q.clock q.bounded w = embed (codingPoint q.map o w) :=
  tendsto_nhds_unique (q.starts w o)
    (embed.continuous.continuousAt.tendsto.comp (u.limit _ ho w))

end Frame
end CutOverlaps.History.Sim
