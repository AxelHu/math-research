module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
# Jacobi triples in a fixed multidegree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

/-- For a pair (x,y), rev interchanges the two arguments. A triple consists
of ([x,y],z), ([y,z],x), ([z,x],y). Slots are formal, before imposing linear
relations. Each pair or its reverse contains a bracket in the first position.
The weight is that of the first entry in a grading of total weight one. -/
structure Slots (B R : Type*) [CommRing R] where
  rev : B → B
  inv : Function.Involutive rev
  tri : B → B → B → Prop
  rot : ∀ {i j k}, tri i j k → tri j k i
  covers : ∀ i, (∃ j k, tri i j k) ∨ (∃ j k, tri (rev i) j k)
  wt : B → R
  opposite : ∀ i, wt (rev i) = 1 - wt i
  total : ∀ {i j k}, tri i j k → wt i + wt j + wt k = 2

variable {R B A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Additional homogeneous linear conditions on evaluations at pairs.
These include the relations of the Lie algebra in either slot. -/
structure Conditions (P : Slots B R) (M : Type*) [AddCommGroup M] [Module R M] where
  allowed : Submodule R (B → M)
  stable : ∀ f ∈ allowed, (fun i => P.wt i • f i) ∈ allowed

variable {P : Slots B R}

def weightMap (P : Slots B R) (M : Type*) [AddCommGroup M] [Module R M] :
    (B → M) →ₗ[R] (B → M) where
  toFun f i := P.wt i • f i
  map_add' f g := by ext i; exact smul_add _ _ _
  map_smul' s f := by ext i; exact smul_comm _ _ _

lemma weightMap_apply (f : B → M) (i : B) :
    weightMap P M f i = P.wt i • f i := rfl

@[ext] structure Current (V : Conditions P M) (A : Type*) [CommRing A] [Algebra R A] where
  val : A →ₗ[R] A →ₗ[R] (B → M)
  mem : ∀ a b, val a b ∈ V.allowed
  skew : ∀ i a b, val a b (P.rev i) = -val b a i
  jac : ∀ {i j k}, P.tri i j k → ∀ a b c,
    val (a*b) c i + val (b*c) a j + val (c*a) b k = 0

@[ext] structure Plain (V : Conditions P M) (A : Type*) [CommRing A] [Algebra R A] where
  val : A →ₗ[R] (B → M)
  mem : ∀ a, val a ∈ V.allowed
  skew : ∀ i a, val a (P.rev i) = -val a i
  jac : ∀ {i j k}, P.tri i j k → ∀ a, val a i + val a j + val a k = 0

/-- The last equation presents Kähler differentials, with val a b i
the value at a db paired against the symmetric invariant indexed by i. -/
@[ext] structure Forms (V : Conditions P M) (A : Type*) [CommRing A] [Algebra R A] where
  val : A →ₗ[R] A →ₗ[R] (B → M)
  mem : ∀ a b, val a b ∈ V.allowed
  symm : ∀ i a b, val a b (P.rev i) = val a b i
  invariant : ∀ {i j k}, P.tri i j k → ∀ a b, val a b i = val a b j
  leibniz : ∀ a b c i, val a (b*c) i = val (a*b) c i + val (a*c) b i

end ChromaticTail

end
end CommutingLifts
