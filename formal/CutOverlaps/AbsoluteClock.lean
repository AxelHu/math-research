import CutOverlaps.RectangularSwapAndLaw

noncomputable section

/-! The ordered multipliers fix the absolute
observations and the beginning and end of every
charge interval. We may reveal grid cells of unstarted
coordinates as well. Under the product reference they
have no effect on conditional means of old coordinates. -/

open Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer

structure Frames (E L K : Type*) [Fintype K] (m : ℕ) where
  mark : Fin m → E → L
  absolute : (Fin m → L) → Fin m → E → Space K
  start : (Fin m → L) → Fin m → ℕ
  stop : (Fin m → L) → ℕ

namespace Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)

def marks (x : Samples p) : Fin m → L := fun i => w.mark i (Rectangle.value p i x)

def field (x : Samples p) (i : Fin m) := w.absolute (w.marks p x) i

def key (k : ℕ) (x : Samples p) (i : Fin m) :=
  Reference.label (w.mark i) (w.field p x i) (Reference.grid θ) k

def test (k : ℕ) (x : Samples p) (i : Fin m) := w.key p θ k x i (Rectangle.value p i x)

def history (k : ℕ) := label (w.test p θ k)

def active (k : ℕ) (i : Fin m) (x : Samples p) :=
  w.start (w.marks p x) i ≤ k ∧ k < w.stop (w.marks p x)

def change (k : ℕ) (i : Fin m) (x : Samples p) :=
  if w.active p k i x then
    Reference.motion (p i) (w.mark i) (w.field p x i) (Reference.grid θ)
      (Rectangle.value p i x) k
  else 0

def rate (k : ℕ) (i : Fin m) (x : Samples p) :=
  if w.active p k i x then
    Reference.variance (p i) (w.mark i) (w.field p x i) (Reference.grid θ) k
      (Rectangle.value p i x)
  else 0

def gate (η : ℝ) (k : ℕ) := {x | ∑ i, w.rate p θ k i x < η}

theorem same {k : ℕ} {x y : Samples p}
    (hy : y ∈ (w.history p θ k).atPoint x) : w.marks p y = w.marks p x := by
  change w.test p θ k y = w.test p θ k x at hy
  exact funext fun i => (Prod.mk.inj (congrFun hy i)).1

theorem fixed {k : ℕ} {x y : Samples p} (eq : w.marks p y = w.marks p x) :
    w.key p θ k y = w.key p θ k x := by
  unfold key field
  rw [eq]

theorem shape (k : ℕ) (x : Samples p) :
    (w.history p θ k).atPoint x = Rectangle.box p (w.key p θ k x) x := by
  ext y
  constructor
  · intro hy
    have eq := w.same p θ hy
    change w.test p θ k y = w.test p θ k x at hy
    intro i
    change w.key p θ k x i (Rectangle.value p i y) = _
    have d := congrFun hy i
    unfold test at d
    rw [w.fixed p θ eq] at d
    exact d
  intro h
  change w.test p θ k y = w.test p θ k x
  have eq : w.marks p y = w.marks p x := funext fun i => (Prod.mk.inj (h i)).1
  funext i
  unfold test
  rw [w.fixed p θ eq]
  exact h i

end Frames
end CutOverlaps.Dictionary

/-! The full list of previous bills is observable in
the current cells. Each gate uses its own shift alone. -/

open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)

theorem label_eq {k : ℕ} {x y : Samples p}
    (hy : y ∈ (w.history p θ k).atPoint x) (i : Fin m) :
    w.key p θ k x i (Rectangle.value p i y) =
      w.key p θ k x i (Rectangle.value p i x) := by
  rw [w.shape] at hy
  exact hy i

theorem previous (k : ℕ) :
    (w.history p θ (k+1)).refines (w.history p θ k) := by
  intro x y hy
  rw [w.shape]
  intro i
  exact Reference.finer _ _ _ k _ _ (w.label_eq p θ hy i)

theorem earlier {k t : ℕ} (le : t ≤ k) :
    (w.history p θ k).refines (w.history p θ t) := by
  induction k, le using Nat.le_induction with
  | base => exact fun _ => Set.Subset.rfl
  | succ k _ ih => exact (w.previous p θ k).trans ih

theorem rate_eq {k : ℕ} {x y : Samples p} (hy : y ∈ (w.history p θ k).atPoint x)
    (i : Fin m) : w.rate p θ k i y = w.rate p θ k i x := by
  have h := w.same p θ hy
  simp only [rate,active,field,h]
  split
  · exact Reference.constant _ _ _ _ _ _ _ (w.label_eq p θ hy i)
  rfl

theorem gate_eq (η : ℝ) {k : ℕ} {x y : Samples p} (hy : y ∈ (w.history p θ k).atPoint x) :
    y ∈ w.gate p θ η k ↔ x ∈ w.gate p θ η k := by
  simp only [gate,Set.mem_setOf_eq,w.rate_eq p θ hy]

theorem change_eq {k : ℕ} {x y : Samples p}
    (hy : y ∈ (w.history p θ (k+1)).atPoint x)
    (i : Fin m) : w.change p θ k i y = w.change p θ k i x := by
  have h := w.same p θ hy
  simp only [change,active,field,h]
  split
  · have fixed (t : ℕ) (le : t ≤ k+1) :=
      Reference.known (p i) (w.mark i) (w.absolute (w.marks p x) i) (Reference.grid θ) t _ _
        (w.label_eq p θ (w.earlier p θ le x hy) i)
    simp only [Reference.motion,Transfer.jump,Reference.path]
    rw [fixed k (by omega),fixed (k+1) le_rfl]
  rfl

theorem visible (η : ℝ) {k : ℕ} {x y : Samples p}
    (hy : y ∈ (w.history p θ k).atPoint x) :
    Predict.carry (w.change p θ) (w.gate p θ η) k y =
      Predict.carry (w.change p θ) (w.gate p θ η) k x := by
  refine sum_congr rfl fun t ht => ?_
  have h := mem_range.mp ht
  have past := w.earlier p θ h.le x hy
  have now := w.earlier p θ (show t+1 ≤ k from h) x hy
  simp only [Predict.paid,w.gate_eq p θ η past,w.change_eq p θ now]

end CutOverlaps.Dictionary.Frames
