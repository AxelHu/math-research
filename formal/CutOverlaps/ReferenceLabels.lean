import CutOverlaps.ReferenceCenter

noncomputable section

/-! Start the single-grid budget after the multiplier
label has already been paid for. The terminal charge
can use any sufficient label, including an exact
translation that may identify many spellings. -/

open Finset Filter
namespace CutOverlaps.Dictionary

theorem Cell.shrink_to {E L J : Type*} (p : Law E) (z : E)
    {f : E → L} {g : E → J} (finer : ∀ x y, g x = g y → f x = f y) :
    Cell.size p g z ≤ Cell.size p f z := by
  refine sum_le_sum fun i _ => ?_
  by_cases eq : g (p.value i) = g z
  · simp only [Cell.part,if_pos eq,if_pos (finer _ _ eq),le_refl]
  rw [Cell.part,if_neg eq]
  exact Cell.nn p f z i

namespace Dyadic

variable {E L : Type*} [PseudoMetricSpace E] (a : Dyadic E L)
    (p : Law E) (i : Fin p.size)

theorem net (n : ℕ) :
    ∑ k ∈ range n, a.charge p i k ≤
      a.charge p i n + 2*a.D*(a.price p i n - a.price p i 0) := by
  induction n with
  | zero => simpa using a.positive p i 0
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih,a.step p i n]

theorem labelled {B A : Type*} (coarse : E → B) (fine : E → A)
    (visible : ∀ x y, a.cell 0 x = a.cell 0 y → coarse x = coarse y)
    (exact_label : ∀ n x y, fine x = fine y → a.cell n x = a.cell n y)
    (T : Finset ℕ) :
    ∑ k ∈ T, a.charge p i k ≤
      2*a.D*(bits (Cell.size p fine (p.value i)) - bits (Cell.size p coarse (p.value i))) := by
  obtain ⟨n,high,eq⟩ := ((eventually_gt_atTop (T.sup id)).and (a.vanish p i)).exists
  have small : T ⊆ range n :=
    fun _ h => mem_range.mpr ((Finset.le_sup (f := id) h).trans_lt high)
  have pay := a.net p i n
  rw [eq,zero_add] at pay
  refine (sum_le_sum_of_subset_of_nonneg small (fun k _ _ => a.positive p i k)).trans
    (pay.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) a.nn)))
  exact sub_le_sub
    (Angles.bits_mono (Cell.positive p fine i) (Cell.shrink_to p _ (exact_label n)))
    (Angles.bits_mono (Cell.positive p _ i) (Cell.shrink_to p _ visible))

end Dyadic
end CutOverlaps.Dictionary

/-! An arbitrary observable on the original spelling
space, together with the multiplier known before
the first grid digit. -/

open Finset
namespace CutOverlaps.Dictionary.Reference
open Transfer

variable {E L J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law E) (M : E → L) (Y : E → V) (a : Dyadic V J)

def label (k : ℕ) (x : E) := (M x,a.cell k (Y x))

def price (x : E) := bits (Cell.size p (fun y => (M y,Y y)) x) - bits (Cell.size p M x)

def point (k : ℕ) := Cell.center p (label M Y a k) Y

def path (x : E) (k : ℕ) := point p M Y a k x

def motion (x : E) (k : ℕ) := jump (path p M Y a x) k

def loss (x : E) (k : ℕ) := (2:ℝ)^k * dist (Y x) (path p M Y a x k)

omit [NormedSpace ℝ V] in
theorem finer (k : ℕ) (x y : E) (eq : label M Y a (k+1) x = label M Y a (k+1) y) :
    label M Y a k x = label M Y a k y :=
  Prod.ext (Prod.mk.inj eq).1 (a.finer k _ _ (Prod.mk.inj eq).2)

omit [NormedSpace ℝ V] in
theorem small (k : ℕ) (x y : E) (eq : label M Y a k x = label M Y a k y) :
    (2:ℝ)^k * dist (Y x) (Y y) ≤ a.D := a.small k _ _ (congrArg Prod.snd eq)

theorem known (k : ℕ) (x y : E) (eq : label M Y a k x = label M Y a k y) :
    point p M Y a k x = point p M Y a k y :=
  Cell.fixed_center p _ Y eq

theorem nonnegative (x : E) (k : ℕ) : 0 ≤ loss p M Y a x k :=
  mul_nonneg (by positivity) dist_nonneg

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem priced (i : Fin p.size) :
    price p M Y (p.value i) ≤ bits (p.weight i) := by
  have h : p.weight i ≤ Cell.size p (fun x => (M x,Y x)) (p.value i) := by
    refine le_trans ?_ (single_le_sum (fun j _ =>
      Cell.nn p (fun x => (M x,Y x)) (p.value i) j) (mem_univ i))
    simp only [Cell.part,if_true,le_refl]
  exact (sub_le_self _ (bits_nonneg (Cell.positive p M i).le (Cell.unit p M _))).trans
    (Angles.bits_mono (p.positive i) h)

end CutOverlaps.Dictionary.Reference
