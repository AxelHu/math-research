import AnalyticOverlaps.Observable

/-! Relative entropy for finite weights. The tests below avoid division
by zero and give a dimension-independent estimate for a whole row. -/

noncomputable section
namespace AnalyticOverlaps.Guard

open Finset Real AnalyticOverlaps.Test

/-- Relative entropy including the mass correction. At a zero reference
mass we use it only for a zero actual mass. -/
def cost (x y : ℝ) := L x - x * log y - x + y

lemma cost_zero (y : ℝ) : cost 0 y = y := by
  simp [cost, L]

lemma tilt_cost {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0)
    (ht : 0 < t) : x * log t - (t - 1) * y ≤ cost x y := by
  rcases hy.eq_or_lt with h|h
  · rw [hs h.symm, ← h, cost_zero]
    simp
  unfold cost
  linarith [tangent hx h ht]

lemma cost_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    0 ≤ cost x y := by
  simpa using tilt_cost hx hy hs zero_lt_one

lemma log_sub_lower {r : ℝ} (hr' : r ≤ 1/2) :
    -r - 2 * r^2 ≤ log (1-r) := by
  have h : 0 < 1-r := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hh
  have hx : (1-r)⁻¹ ≤ 1+r+2*r^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg r)]
  linarith

/-- Linearized variation bound useful for products of partial injections.
One small parameter is shared by all atoms and all comparison words. -/
lemma variation {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    r * |x-y| ≤ cost x y + 2*r^2*x := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have ht := tilt_cost hx hy hs (show 0 < 1+r by linarith)
    linarith [mul_le_mul_of_nonneg_left (tilt_lower hr) hx,
      mul_nonneg (sq_nonneg r) hx]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have ht := tilt_cost hx hy hs (show 0 < 1-r by linarith)
  linarith [mul_le_mul_of_nonneg_left (log_sub_lower hr') hx]

variable {I J : Type*} [Fintype I]

def penalty (x y : I → ℝ) := ∑ i, cost (x i) (y i)

lemma penalty_nonneg {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, y i = 0 → x i = 0) : 0 ≤ penalty x y :=
  sum_nonneg fun i _ => cost_nonneg (hx i) (hy i) (hs i)

lemma variation_sum {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, y i = 0 → x i = 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    r * (∑ i, |x i - y i|) ≤ penalty x y + 2*r^2*(∑ i, x i) := by
  unfold penalty
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => variation (hx i) (hy i) (hs i) hr hr'

/-- Grouping atoms into fibers. -/
def aggregate [DecidableEq J] (f : I → J) (x : I → ℝ) (j : J) :=
  ∑ i ∈ univ.filter (fun i => f i = j), x i

variable [DecidableEq J]

lemma aggregate_nonneg (f : I → J) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (j : J) :
    0 ≤ aggregate f x j := sum_nonneg fun i _ => hx i

lemma aggregate_total [Fintype J] (f : I → J) (x : I → ℝ) :
    ∑ j, aggregate f x j = ∑ i, x i := sum_fiberwise univ f x

lemma le_aggregate (f : I → J) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (i : I) :
    x i ≤ aggregate f x (f i) :=
  single_le_sum (f := x) (fun i _ => hx i) (by simp)

lemma aggregate_mul [Fintype J] (f : I → J) (x : I → ℝ) (g : J → ℝ) :
    ∑ j, aggregate f x j * g j = ∑ i, x i * g (f i) := by
  conv_rhs => rw [← sum_fiberwise univ f (fun i => x i * g (f i))]
  refine sum_congr rfl fun j _ => ?_
  unfold aggregate
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma aggregate_zero (f : I → J) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {j : J} (h : aggregate f x j = 0) {i : I} (hi : f i = j) : x i = 0 := by
  have e := le_aggregate f hx i
  rw [hi, h] at e
  exact le_antisymm e (hx i)

lemma aggregate_support (f : I → J) {x y : I → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, y i = 0 → x i = 0)
    (j : J) (h : aggregate f y j = 0) : aggregate f x j = 0 :=
  sum_eq_zero fun i hi => hs i (aggregate_zero f hy h (mem_filter.mp hi).2)

lemma cost_as_tilt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cost a b = a * log (a/b) - (a/b - 1)*b := by
  rw [log_div ha.ne' hb.ne', sub_mul, div_mul_cancel₀ _ hb.ne']
  unfold cost L
  ring

lemma cost_aggregate_le (f : I → J) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, y i = 0 → x i = 0)
    (j : J) :
    cost (aggregate f x j) (aggregate f y j) ≤
       aggregate f (fun i => cost (x i) (y i)) j := by
  rcases (aggregate_nonneg f hx j).eq_or_lt with h|h
  · rw [← h, cost_zero]
    apply le_of_eq
    refine sum_congr rfl fun i hi => ?_
    change y i = cost (x i) (y i)
    rw [aggregate_zero f hx h.symm (mem_filter.mp hi).2, cost_zero]
  have h' := (aggregate_nonneg f hy j).lt_of_ne (Ne.symm fun hy' =>
    h.ne' (aggregate_support f hy hs j hy'))
  rw [cost_as_tilt h h']
  let t := aggregate f x j / aggregate f y j
  change aggregate f x j * log t - (t-1)*aggregate f y j ≤ _
  unfold aggregate
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => tilt_cost (hx i) (hy i) (hs i) (div_pos h h')

/-- The data processing inequality needs no positivity of unused cells. -/
theorem penalty_aggregate [Fintype J] (f : I → J) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, y i = 0 → x i = 0) :
    penalty (aggregate f x) (aggregate f y) ≤ penalty x y := by
  refine (sum_le_sum (s := univ) (fun j _ => cost_aggregate_le f hx hy hs j)).trans_eq ?_
  exact aggregate_total f _

end AnalyticOverlaps.Guard
