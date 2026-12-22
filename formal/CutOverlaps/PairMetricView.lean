import CutOverlaps.PairMetricAction

/-! A finite Euclidean observation with Lipschitz constant one,
inverse constant two and an exact scalar distance for common prefixes. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

theorem common_distance (n : ℕ) (x y : Path A) (eq : block 0 n y = block 0 n x) :
    dist (point r norm x) (point r norm y) =
      (multiply s n x).ratio * dist (point r norm (shift n x)) (point r norm (shift n y)) := by
  change dist (Natural.code r norm x) (Natural.code r norm y) = _
  rw [Past.split_code r norm n x,Past.split_code r norm n y,
    Natural.same_translation eq,multiply_depends s n eq,dist_add_left,RatioMark.metric]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def readings (T : Finset (Axis K)) : Coding A ↥T where
  value x a := ⟪a.val.val,Natural.code r norm x⟫
  measurable a := (show Continuous (fun z : Space K => ⟪a.val.val,z⟫) by fun_prop).measurable.comp
    (Natural.measurable r norm)
  bound := 1
  bounded x a := Quotient.axial_bound r norm a.val x
  future x y eq := by rw [Quotient.future_equal r norm eq]

def view {T : Finset (Axis K)} (h : detects T) : Presentation (actions norm) ↥T where
  coding := readings r norm T
  point := point r norm
  step := point_step r norm
  upper := by
    intro x y a
    change |⟪a.val.val,Natural.code r norm x⟫ - ⟪a.val.val,Natural.code r norm y⟫| ≤
      dist (Natural.code r norm x) (Natural.code r norm y)
    rw [←inner_sub_right,dist_eq_norm,←Real.norm_eq_abs]
    apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    rw [a.val.property,one_mul]
  lower := by
    intro x y t nn near
    change dist (Natural.code r norm x) (Natural.code r norm y) ≤ _
    rw [dist_eq_norm]
    apply h _ _ nn
    intro a ha
    rw [inner_sub_right]
    exact near ⟨a,ha⟩

theorem view_measurable {T : Finset (Axis K)} (h : detects T) :
    Measurable (view r norm h).point := point_measurable r norm

end CutOverlaps.Dictionary.MetricCode
