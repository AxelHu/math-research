module
public import CommutingLifts.JetNextWeights
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# From the skew row equations to a mixed derivative depending only on the endpoints
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Blocks

variable {I V : Type*} [AddCommGroup V]

/-- Only the same-row bracket is needed for the repeated triple. -/
theorem repeated (A B C : I → AddMonoid.End V) (F G : I → V)
    (comm : ∀ i v, A i (B i v) - B i (A i v) = C i v)
    (same : ∀ i, B i (G i) = 0)
    (skew : ∀ i, B i (F i) + A i (G i) = 0)
    (long : ∀ i, C i (G i) = 0)
    (mixed : ∀ i j, i ≠ j → B i (F j) = 0)
    (switch : ∀ i j v, B i (B j v) = B j (B i v))
    (i j k : I) : B i (B j (F k)) = 0 := by
  by_cases h : j = k
  swap
  · rw [mixed j k h, map_zero]
  subst j
  by_cases h : i = k
  · subst i
    have eq := sub_eq_zero.mp ((comm k (G k)).trans (long k))
    rw [same, map_zero] at eq
    rw [eq_neg_of_add_eq_zero_left (skew k), map_neg, ← eq, neg_zero]
  · rw [switch, mixed i k h, map_zero]

variable [LinearOrder I]

/-- The two off-diagonal blocks and the three vertical Lie actions.
The relations are the matrix-unit brackets on arguments in the ambient module. -/
structure Action (I V : Type*) [LinearOrder I] [AddCommGroup V] where
  A : I → I → AddMonoid.End V
  B : I → I → AddMonoid.End V
  X : I → I → AddMonoid.End V
  Y : I → I → AddMonoid.End V
  Z : I → I → AddMonoid.End V
  XA : ∀ i j, i < j → ∀ v, X i j (A j j v) = A i j v + A j j (X i j v)
  XB : ∀ i j, i < j → ∀ k v, X i j (B k k v) = B k k (X i j v)
  YA : ∀ j k, j < k → ∀ i, i ≤ j → ∀ v,
    Y j k (A i j v) = A i j (Y j k v) - A i k v
  YB : ∀ j k, j < k → ∀ l, k ≤ l → ∀ v,
    Y j k (B k l v) = B j l v + B k l (Y j k v)
  ZA : ∀ k l, k < l → ∀ i j, i ≤ j → ∀ v,
    Z k l (A i j v) = A i j (Z k l v)
  ZB : ∀ k l, k < l → ∀ v,
    Z k l (B k k v) = B k k (Z k l v) - B k l v

namespace Action
variable (op : Action I V) (g : V)

structure Input : Prop where
  first : ∀ i j, i < j → op.X i j g = 0
  middle : ∀ j k, j < k → op.Y j k g = 0
  last : ∀ k l, k < l → op.Z k l g = 0
  off : ∀ j k, j ≠ k → op.B k k (op.A j j g) = 0

variable {op g}

lemma left (h : Input op g) (i j k : I) (hij : i ≤ j) (hne : j ≠ k) :
    op.B k k (op.A i j g) = 0 := by
  rcases lt_or_eq_of_le hij with lt|rfl
  · have e := congrArg (op.X i j) (h.off j k hne)
    rw [op.XB i j lt, op.XA i j lt, h.first i j lt, map_zero, add_zero, map_zero] at e
    exact e
  · exact h.off _ _ hne

theorem disjoint (h : Input op g) (i j k l : I) (hij : i ≤ j) (hkl : k ≤ l)
    (hne : j ≠ k) : op.B k l (op.A i j g) = 0 := by
  rcases lt_or_eq_of_le hkl with lt|rfl
  · have e := congrArg (op.Z k l) (left h i j k hij hne)
    rw [op.ZB k l lt, op.ZA k l lt i j hij, h.last k l lt, map_zero, map_zero,
      zero_sub, map_zero, neg_eq_zero] at e
    exact e
  · exact left h _ _ _ hij hne

theorem slide (h : Input op g) (i j k l : I)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    op.B j l (op.A i j g) = op.B k l (op.A i k g) := by
  rcases lt_or_eq_of_le hjk with lt|rfl
  · have e := congrArg (op.Y j k) (disjoint h i j k l hij hkl lt.ne)
    rw [op.YB j k lt l hkl, op.YA j k lt i hij, h.middle j k lt,
      map_zero, zero_sub, map_neg, map_zero, ← sub_eq_add_neg, sub_eq_zero] at e
    exact e
  · rfl

def coefficient (op : Action I V) (g : V) (i l : I) := op.B i l (op.A i i g)

theorem contraction (h : Input op g) (i j k l : I) (hij : i ≤ j) (hkl : k ≤ l) :
    op.B k l (op.A i j g) = if j = k then coefficient op g i l else 0 := by
  split
  next eq =>
    subst k
    exact (slide h i i j l le_rfl hij hkl).symm
  next ne => exact disjoint h i j k l hij hkl ne
end Action
end Blocks

end JetNext

end
end CommutingLifts
