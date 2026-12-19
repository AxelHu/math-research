import SharpChain.FourFree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A bipartite graph with designated light vertices gains one vertex on each side. -/

namespace SharpChain

universe u v

variable {X : Type u} {Y : Type v}

/-- The two new vertices are adjacent to one another and to opposite light vertices. -/
def augment (R : X → Y → Prop) (L : X → Prop) (U : Y → Prop) :
    Option X → Option Y → Prop
  | none, none => True
  | some x, none => L x
  | none, some y => U y
  | some x, some y => R x y

/-- The three restrictions on light vertices, in addition to the original graph bound. -/
structure LightConditions (R : X → Y → Prop) (L : X → Prop) (U : Y → Prop) : Prop where
  base : FourFree R
  disjoint : ∀ {x y}, R x y → L x → U y → False
  left : ∀ {x x' y}, R x y → R x' y → L x → L x' → x = x'
  right : ∀ {x y y'}, R x y → R x y' → U y → U y' → y = y'

variable {R : X → Y → Prop} {L : X → Prop} {U : Y → Prop}

/-- An all-old rectangle, a rectangle with one new vertex, and one with two new
vertices are excluded by different fields of the hypotheses. -/
theorem LightConditions.fourFree (h : LightConditions R L U) : FourFree (augment R L U) := by
  rintro (_ | x) (_ | x') (_ | y) (_ | y') e f g k
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | skip
  · exact (h.disjoint k g f).elim
  · exact (h.disjoint g k e).elim
  · exact Or.inr (congrArg some (h.right g k e f))
  · exact (h.disjoint f e k).elim
  · exact (h.disjoint e f g).elim
  · exact Or.inr (congrArg some (h.right e f g k))
  · exact Or.inl (congrArg some (h.left f k e g))
  · exact Or.inl (congrArg some (h.left e g f k))
  · exact (h.base e f g k).imp (congrArg some) (congrArg some)

noncomputable section

open scoped Classical
variable [Fintype X] [Fintype Y]

/-- Number of vertices outside a given class, used for both parts. -/
def outsideCount (L : X → Prop) : ℕ :=
  ∑ x, if L x then 0 else 1

/-- Number of missing oriented edges. -/
def missingCount (R : X → Y → Prop) : ℕ :=
  ∑ x, outsideCount (R x)

theorem outsideCount_eq (L : X → Prop) :
    outsideCount L = (Finset.univ.filter fun x => ¬ L x).card := by
  simpa only [outsideCount, ite_not, Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun x => ¬ L x) Finset.univ)

theorem missingCount_eq (R : X → Y → Prop) :
    missingCount R = ∑ x, (Finset.univ.filter fun y => ¬ R x y).card := by
  simp only [missingCount, outsideCount_eq]

/-- Missing edges of the augmented graph consist precisely of old missing edges
and one additional nonedge for each old vertex that is not light. -/
theorem missingCount_augment (R : X → Y → Prop) (L : X → Prop) (U : Y → Prop) :
    missingCount (augment R L U) = missingCount R + (outsideCount L + outsideCount U) := by
  simp only [missingCount, outsideCount, Fintype.sum_option, augment, if_true,
    zero_add, Finset.sum_add_distrib]
  ac_rfl

end

end SharpChain
