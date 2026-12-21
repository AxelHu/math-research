import CutOverlaps.BookAffine

/-! Equality of the ordered list of block linear factors
implies equality of every preceding product. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine

variable {A E : Type*} [Nonempty A] [AddCommMonoid E]
    (f : A → AddMonoid.End E) (c : A → E) {b t : ℕ}

def factors (b t : ℕ) (w : Word A (t*b)) (i : Fin t) :=
  multiply f b (shift ↑(i.val*b) (extend w))

theorem preceding {u w : Word A (t*b)} (same : factors f b t u = factors f b t w)
    (k : ℕ) (le : k ≤ t) :
    multiply f (k*b) (extend u) = multiply f (k*b) (extend w) := by
  induction k with
  | zero => rw [zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul,multiply_add,multiply_add,ih (by omega)]
    exact congrArg (_ * ·) (congrFun same ⟨k,le⟩)

def vectors (b t : ℕ) (w : Word A (t*b)) (i : Fin t × Word A b) :=
  multiply f (i.1.val*b) (extend w) (point f c b (extend i.2))

def select (b t : ℕ) (w : Word A (t*b)) (i : Fin t) : Fin t × Word A b :=
  (i,block 0 b (shift ↑(i.val*b) (extend w)))

theorem contribution {u w : Word A (t*b)} (same : factors f b t u = factors f b t w)
    (i : Fin t) :
    vectors f c b t w (select b t u i) =
      multiply f (i.val*b) (extend u) (point f c b (shift ↑(i.val*b) (extend u))) := by
  unfold vectors select
  dsimp only
  rw [preceding f same i.val i.isLt.le]
  unfold point
  rw [multiply_depends (letter f c) b (read_extend _)]

end CutOverlaps.Dictionary.Affine
