import CutOverlaps.HistorySimAction
import CutOverlaps.PlaneIntrinsic
import CutOverlaps.PairCurveBalls

/-! On a fixed disk of radius two, even equality in the translation
bound leaves room around every image. The intrinsic theorem supplies
exact dimensionality before any irreducibility argument. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open Metric

def disk := closedBall (0 : ℂ) 2

theorem zero_mem : (0 : ℂ) ∈ disk := mem_closedBall_self (by norm_num)

namespace Frame
variable {A : Type*} (q : Frame A)

theorem inner (i : A) : MapsTo (q.map i) disk (interior disk) := by
  intro z hz
  apply ball_subset_interior_closedBall
  rw [mem_ball,dist_zero_right]
  have le : ‖z‖ ≤ 2 := by simpa only [disk,mem_closedBall,dist_zero_right] using hz
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_left le (norm_nonneg (q.a i)),q.bound i,(q.size i).2]

theorem small (i : A) (z : ℂ) (_ : z ∈ disk) : ‖deriv (q.map i) z‖ < 1 := by
  rw [q.derivative]
  exact q.contract i

theorem smooth (i : A) : AnalyticOnNhd ℂ (q.map i) univ := by
  intro z _
  exact (analyticAt_const.mul analyticAt_id).add analyticAt_const

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem realized (p : Process A) (hp : p.Positive) :
    ∃ r : Realized q.map disk Bool, r.Intrinsic p ∧ r.observation.ratio p ≤ 2 := by
  have compact : IsCompact disk := isCompact_closedBall _ _
  have live : disk.Nonempty := ⟨_,zero_mem⟩
  have strict (i : A) (z : ℂ) (_ : z ∈ disk) (w : ℂ) (_ : w ∈ disk) (ne : z ≠ w) :
      dist (q.map i z) (q.map i w) < dist z w := by
    rw [q.metric]
    exact mul_lt_of_lt_one_left (dist_pos.mpr ne) (q.contract i)
  have inj (i : A) : InjOn (q.map i) univ := by
    intro z _ w _ e
    exact mul_left_cancel₀ (norm_pos_iff.mp (q.positive i)) (add_right_cancel e)
  obtain ⟨r,_,_,test⟩ := Realized.plane_intrinsic compact live isOpen_univ (subset_univ _)
    q.inner strict q.small inj (fun i => (q.smooth i).differentiableOn)
  obtain ⟨d⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    (fun i => (q.inner i).mono_right interior_subset)
    (fun i => (q.smooth i).mono (subset_univ _)) q.small
  exact ⟨r,test p hp,by simpa using r.observation.ratio_cap d live r.contains p⟩

variable (r : Realized q.map disk Bool)

omit [MeasurableSingletonClass A] in
theorem coded (w : Path A) :
    Natural.code q.clock q.bounded w = embed (r.observation.point w) := by
  refine tendsto_nhds_unique (Natural.tends q.clock q.bounded w) ?_
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [r.system.shrinking.uniform pos] with n close
  have near := close w ⟨0,r.contains zero_mem⟩ (r.observation.point (shift n w))
  rw [r.observation.word,Subtype.dist_eq,r.system.value] at near
  change dist (multiply q.letter n w 0) _ < ε
  rw [←embed.map_zero,q.product,embed.isometry.dist_eq]
  exact near

theorem exact_dim (p : Process A) (h : r.Intrinsic p) :
    Ball.Exact (q.image p) (r.observation.ratio p) := by
  have exact' := Curve.transport (measurable_subtype_coe.comp r.observation.on_core)
    (Natural.measurable q.clock q.bounded) zero_lt_one
    (by intro x y; rw [q.coded r,q.coded r,embed.isometry.dist_eq,one_mul]; exact le_rfl)
    (by intro x y; rw [q.coded r,q.coded r,embed.isometry.dist_eq,one_mul]; exact le_rfl)
    (div_nonneg h.2.1 h.1.le) h.2.2.2.2.1.pointwise
  exact exact'.pointwise

end Frame
end CutOverlaps.History.Sim
