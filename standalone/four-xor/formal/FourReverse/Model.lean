module

public import FourReverse.Products

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

/-- Normalized perfect play. Only invertibility, locality and the action
on a single vector are used. The space X may be infinite. -/
structure Model (L : I → Y →+ G) (s : Y → Angle) (X : Type*) where
  state : X
  scalar : Angle → Perm X
  zero : scalar 0 = 1
  add : ∀ a b, scalar (a+b) = scalar a * scalar b
  faithful : Function.Injective fun a => scalar a state
  V : I → G → Perm X
  norm : ∀ i, V i 0 = 1
  sites : ∀ {i j}, i ≠ j → ∀ x y, Commute (V i x) (V j y)
  central : ∀ a i x, Commute (scalar a) (V i x)
  win : ∀ z, joint (fun i => V i (L i z)) state = scalar (s z) state

namespace Model

variable (R : Model L s X)

lemma scalars (a b : Angle) : Commute (R.scalar a) (R.scalar b) := by
  unfold Commute SemiconjBy
  rw [← R.add, add_comm, R.add]

lemma scalar_neg (a : Angle) : R.scalar (-a) = (R.scalar a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← R.add, neg_add_cancel, R.zero]

def row (z : Y) (i : I) := R.V i (L i z)

lemma row_apart (x y : Y) : Apart (R.row x) (R.row y) := fun _ _ h => R.sites h _ _

lemma eval_row (z : Y) : joint (R.row z) R.state = R.scalar (s z) R.state := R.win z

lemma row_comm (z : Y) (a : Angle) : Commute (R.scalar a) (joint (R.row z)) :=
  joint_commute fun i => R.central _ i _

lemma move {f g : Perm X} (hc : Commute f g) (x : X) : f (g x) = g (f x) :=
  DFunLike.congr_fun hc.eq x

lemma eval_inv (z : Y) : (joint (R.row z))⁻¹ R.state = R.scalar (-(s z)) R.state := by
  apply (joint (R.row z)).injective
  rw [← Perm.mul_apply, mul_inv_cancel, move (R.row_comm _ _).symm, R.eval_row,
    ← Perm.mul_apply, ← R.add, neg_add_cancel, R.zero]

def multiplier (i : I) (x y : G) : Perm X :=
  defect (R.V i x) (R.V i y) (R.V i (x+y))

def factors (z w : Y) (i : I) : Perm X :=
  R.multiplier i (L i z) (L i w)

lemma split (z w : Y) : joint (R.factors z w) =
    defect (joint (R.row z)) (joint (R.row w)) (joint (R.row (z+w))) := by
  unfold defect
  rw [← joint_inv (R.row_apart (z+w) _), ← joint_mul (R.row_apart z w),
    ← joint_mul ((R.row_apart z (z+w)).mul_left (R.row_apart w _)).inv_right]
  apply congrArg joint
  funext i
  simp [factors, multiplier, defect, row]

def delta (s : Y → Angle) (z w : Y) := s z + s w - s (z+w)

lemma eval_factors (z w : Y) :
    joint (R.factors z w) R.state = R.scalar (delta s z w) R.state := by
  rw [R.split]
  simp only [defect, Perm.mul_apply]
  rw [R.eval_inv, move (R.row_comm _ _).symm, R.eval_row, move (R.row_comm _ _).symm,
    move (R.row_comm _ _).symm, R.eval_row, ← Perm.mul_apply, ← R.add, ← Perm.mul_apply, ← R.add]
  congr 2
  unfold delta
  abel

end Model

end FourReverse
