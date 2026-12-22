import CutOverlaps.PairMetricNet
import CutOverlaps.Presentation

/-! The affine similarities acting on the closed unit ball. Its
coding is exactly the existing Euclidean code, viewed as a subtype. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

abbrev Disk (K : Type*) [Fintype K] := ↥(Metric.closedBall (0 : Space K) 1)

def applyLetter {s : A → RatioMark K} {c : A → Space K}
    (norm : Layout.normalized s c) (a : A) (x : Disk K) : Disk K := by
  refine ⟨c a + (s a).act x.val,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have h : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  have eq : ‖(s a).act x.val‖ = (s a).ratio * ‖x.val‖ := by
    simpa only [map_zero,dist_zero_right] using (s a).metric x.val 0
  exact (norm_add_le _ _).trans ((add_le_add le_rfl
    (eq.trans_le (mul_le_of_le_one_right (s a).pos.le h))).trans (norm a))

include norm in
theorem letter_distance (a : A) (x y : Disk K) :
    dist (applyLetter norm a x) (applyLetter norm a y) = (s a).ratio * dist x y := by
  change dist (c a + (s a).act x.val) (c a + (s a).act y.val) = _
  rw [dist_add_left,(s a).metric]
  rfl

def actions {s : A → RatioMark K} {c : A → Space K}
    (norm : Layout.normalized s c) (a : A) : Action (Disk K) where
  map := ⟨applyLetter norm a,(continuous_const.add ((s a).continuous.comp
    continuous_subtype_val)).subtype_mk _⟩
  contracts x y := (letter_distance norm a x y).trans_le
    (mul_le_of_le_one_left dist_nonneg (s a).small)

theorem injective (a : A) : Function.Injective (actions norm a).map := by
  intro x y e
  have eq := letter_distance norm a x y
  change dist ((actions norm a).map x) ((actions norm a).map y) = _ at eq
  rw [e,dist_self] at eq
  exact dist_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (s a).pos.ne')

def point (w : Path A) : Disk K :=
  ⟨Natural.code r norm w,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Quotient.code_bound r norm w⟩

theorem point_step (w : Path A) :
    (actions norm (w 0)).map (point r norm (shift 1 w)) = point r norm w := by
  refine Subtype.ext ?_
  change c (w 0) + (s (w 0)).act (Natural.code r norm (shift 1 w)) = Natural.code r norm w
  have e : Natural.B s c 1 w = c (w 0) := by
    change c (w 0) + (s (w 0)).act 0 = _
    rw [map_zero,add_zero]
  have h := Past.split_code r norm 1 w
  rw [e,Nat.cast_one] at h
  exact h.symm

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem point_measurable : Measurable (point r norm) :=
  (Natural.measurable r norm).subtype_mk

end CutOverlaps.Dictionary.MetricCode
