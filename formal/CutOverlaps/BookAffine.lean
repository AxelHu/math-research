import CutOverlaps.BookRare

/-! Products of affine maps. The linear parts are arbitrary
additive endomorphisms. In particular they need not commute.
The first letter acts on the left. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine

variable {A E : Type*} [AddCommMonoid E] (f : A → AddMonoid.End E) (c : A → E)

def letter (a : A) : Function.End E := fun y => c a + f a y

def point (n : ℕ) (x : Path A) := multiply (letter f c) n x 0

theorem action (n : ℕ) (x : Path A) (y : E) :
    multiply (letter f c) n x y = point f c n x + multiply f n x y := by
  induction n generalizing y with
  | zero =>
    change y = (0:E) + y
    rw [zero_add]
  | succ n ih =>
    change multiply (letter f c) n x (c (x n) + f (x n) y) =
      multiply (letter f c) n x (c (x n) + f (x n) 0) + multiply f n x (f (x n) y)
    rw [ih,ih,map_zero,add_zero,map_add,add_assoc]

theorem split (a b : ℕ) (x : Path A) :
    point f c (a+b) x = point f c a x + multiply f a x (point f c b (shift a x)) := by
  rw [point,multiply_add]
  exact action f c a x (point f c b (shift a x))

theorem expansion (b t : ℕ) (x : Path A) :
    point f c (t*b) x =
      ∑ i : Fin t, multiply f (i.val*b) x (point f c b (shift ↑(i.val*b) x)) := by
  induction t with
  | zero =>
    simp only [zero_mul,Finset.univ_eq_empty,Finset.sum_empty]
    rfl
  | succ t ih =>
    rw [Nat.succ_mul,split,ih,Fin.sum_univ_castSucc]
    rfl

end CutOverlaps.Dictionary.Affine
