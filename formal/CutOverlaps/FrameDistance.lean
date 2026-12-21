import CutOverlaps.Barycenter
import CutOverlaps.CurrentReading

/-! The cost of a true spelling controls the sum of conditional
distances in its reference cells, even if ordered prefix products
are functions of the same full sample. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames
open Transfer Ledger

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)

def position (i : Fin m) (x : Samples p) := w.field p x i (Rectangle.value p i x)

def travel (i : Fin m) (u : ℕ) (x : Samples p) :=
  (2:ℝ)^u * Ledger.scatter (Narrow.copies p) (w.history p θ u) (w.position p i) x

def movement (u : ℕ) (x : Samples p) := ∑ i, w.travel p θ i u x

theorem travel_nn (i : Fin m) (u : ℕ) (x : Samples p) : 0 ≤ w.travel p θ i u x := by
  unfold travel Ledger.scatter
  rw [sample_eq]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => dist_nonneg)

theorem movement_nn (u : ℕ) (x : Samples p) : 0 ≤ w.movement p θ u x :=
  sum_nonneg fun i _ => w.travel_nn p θ i u x

theorem travel_cost (i : Fin m) (x : Samples p) (S : Finset ℕ) :
    ∑ u ∈ S, w.travel p θ i u x ≤ 2*extent K*bits ((p i).weight (x i)) := by
  let Y := w.field p x i
  let M := w.mark i
  let a := Reference.grid θ
  letI : PseudoMetricSpace E := PseudoMetricSpace.induced Y inferInstance
  let b : Dyadic E (L × (K → ℤ)) := {
    cell := Reference.label M Y a
    D := a.D
    nn := a.nn
    finer := Reference.finer M Y a
    small := Reference.small M Y a }
  have fine : ∀ n y z, (M y,Y y) = (M z,Y z) → b.cell n y = b.cell n z := by
    intro n y z eq
    exact Prod.ext (Prod.mk.inj eq).1 (congrArg (a.cell n) (Prod.mk.inj eq).2)
  have budget : ∑ u ∈ S, b.charge (p i) (x i) u ≤
      2*extent K*Reference.price (p i) M Y ((p i).value (x i)) :=
    b.labelled (p i) (x i) M (fun y => (M y,Y y)) (fun _ _ eq => congrArg Prod.fst eq) fine S
  refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (budget.trans
    (mul_le_mul_of_nonneg_left (Reference.priced _ _ _ _) (by unfold extent; positivity)))
  rw [travel,Ledger.scatter,avg,Kernel.mean _ _ (w.history_live p θ u x)]
  let f := fun z => dist (Y (Rectangle.value p i x)) (Y z)
  have eq (z) (hz : z ∈ (w.history p θ u).atPoint x) :
      dist (w.position p i x) (w.position p i z) = f (Rectangle.value p i z) := by
    simp only [position,field,w.same p θ hz,f,Y]
  rw [w.shape] at eq ⊢
  exact congrArg ((2:ℝ)^u*·) (Rectangle.by_value p _ i x f _ eq)

theorem motion_budget {P : Measure (Samples p)} [IsProbabilityMeasure P]
    (law : Predict.marginals p P) (S : Finset ℕ) :
    ∑ u ∈ S, (∫ x, w.movement p θ u x ∂P) ≤ 2*extent K*separate p := by
  rw [← integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have h (x : Samples p) :
      ∑ u ∈ S, w.movement p θ u x ≤
        2*extent K*(∑ i, bits ((p i).weight (x i))) := by
    unfold movement
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i _ => w.travel_cost p θ i x S
  refine (integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h).trans_eq ?_
  rw [integral_const_mul,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact congrArg (2*extent K*·) (sum_congr rfl fun i _ => Predict.one_coordinate p P law i)

theorem shifted_motion {P : Measure (Samples p)} [IsProbabilityMeasure P]
    (law : Predict.marginals p P) (T b : ℕ) :
    Ledger.total P T (fun t x => w.movement p θ (t+b) x) ≤ 2*extent K*separate p := by
  have e := w.motion_budget p θ law ((range T).image (·+b))
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at e
  exact e

theorem subtotal (f : Samples p → Space K) (u : ℕ) (x : Samples p)
    (S : Finset (Fin m)) (fixed : ∀ y ∈ (w.history p θ u).atPoint x,
      f y = ∑ i ∈ S, w.position p i y) :
    (2:ℝ)^u * Ledger.scatter (Narrow.copies p) (w.history p θ u) f x ≤ w.movement p θ u x := by
  have same (y) (hy : y ∈ (w.history p θ u).atPoint x) :
      dist (f x) (f y) ≤ ∑ i, dist (w.position p i x) (w.position p i y) := by
    rw [fixed x ((w.history p θ u).mem x),fixed y hy,dist_eq_norm,←sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [←dist_eq_norm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => dist_nonneg
  refine (mul_le_mul_of_nonneg_left
    (avg_mono _ (w.history_live p θ u x) (f := fun y => dist (f x) (f y))
      (g := fun y => ∑ i, dist (w.position p i x) (w.position p i y)) same)
    (by positivity : 0 ≤ (2:ℝ)^u)).trans_eq ?_
  simp only [movement,travel,Ledger.scatter,sample_eq,
    integral_finset_sum _ (fun _ _ => Integrable.of_finite),mul_sum]

end CutOverlaps.Dictionary.Frames
