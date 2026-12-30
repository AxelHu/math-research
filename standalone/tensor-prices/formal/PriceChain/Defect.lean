module
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Power pairings and characteristic vectors

In characteristic two the diagonal of a symmetric bilinear form
is the square of a linear functional. A vector representing this
functional always exists over a finite field, even when the form
is singular. Its value under the previous power pairing detects
a missing chain length.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup T] [Module K T]

abbrev Form (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  LinearMap.BilinForm K E

abbrev Series (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  ℕ → Form K E

def block (A : Form K E) (B : Form K T) : Form K (E × T) :=
  A.comp (LinearMap.fst ..) (LinearMap.fst ..) +
  B.comp (LinearMap.snd ..) (LinearMap.snd ..)

@[simp] lemma block_apply (A : Form K E) (B : Form K T) (x y : E × T) :
    block A B x y = A x.1 y.1 + B x.2 y.2 := rfl

def join (A : Series K E) (B : Series K T) : Series K (E × T) :=
  fun j => block (A j) (B j)

def Equivalent (A : Series K E) (B : Series K T) : Prop :=
  ∃ e : E ≃ₗ[K] T, ∀ j x y, B j (e x) (e y) = A j x y

/-- A characteristic vector. The definition does not choose a complement
to the radical. -/
def Represents (B : Form K E) (x : E) : Prop :=
  ∀ y, (B x y) ^ 2 = B y y

/-- A nonalternating witness of length k+1. -/
def Witness (B : Series K E) (k : ℕ) : Prop :=
  ∃ x, (∀ y, B (k + 1) x y = 0) ∧ B k x x ≠ 0

section Two
variable [CharP K 2]

theorem square_injective : Function.Injective (fun x : K => x ^ 2) := by
  intro x y he
  change x ^ 2 = y ^ 2 at he
  apply CharTwo.add_eq_zero.mp
  rw [← sq_eq_zero_iff, CharTwo.add_sq, he, CharTwo.add_self_eq_zero]

lemma diag_add {B : Form K E} (hs : B.IsSymm) (x y : E) :
    B (x + y) (x + y) = B x x + B y y := by
  simp only [map_add, LinearMap.add_apply]
  rw [hs.eq y x, add_assoc, ← add_assoc (B x y), CharTwo.add_self_eq_zero, zero_add]

lemma Represents.add {A : Form K E} {B : Form K T} {x : E} {y : T}
    (hx : Represents A x) (hy : Represents B y) : Represents (block A B) (x,y) := by
  intro z
  rw [block_apply, block_apply, CharTwo.add_sq, hx, hy]

lemma Represents.agree {B : Form K E} {x y : E} (hx : Represents B x) (hy : Represents B y) :
    ∀ z, B (x + y) z = 0 := by
  intro z
  rw [map_add, LinearMap.add_apply, CharTwo.add_eq_zero]
  exact square_injective ((hx z).trans (hy z).symm)

variable [Finite K]

def root (a : K) := (Finite.surjective_of_injective (square_injective (K := K)) a).choose

lemma root_sq (a : K) : root a ^ 2 = a :=
  (Finite.surjective_of_injective (square_injective (K := K)) a).choose_spec

def diagonal {B : Form K E} (hs : B.IsSymm) : E →ₗ[K] K where
  toFun x := root (B x x)
  map_add' x y := by
    apply square_injective
    dsimp only
    rw [CharTwo.add_sq, root_sq, root_sq, root_sq, diag_add hs]
  map_smul' a x := by
    apply square_injective
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, root_sq, mul_pow]
    ring

theorem exists_rep [FiniteDimensional K E] {B : Form K E} (hs : B.IsSymm) :
    ∃ x, Represents B x := by
  let _ := Module.Free.of_divisionRing K (LinearMap.range B)
  obtain ⟨s,hs'⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict
    (LinearMap.range_rangeRestrict B)
  obtain ⟨f,hf⟩ := LinearMap.exists_extend ((diagonal hs).comp s)
  obtain ⟨x,hx⟩ := (Module.evalEquiv K E).surjective f
  refine ⟨x,fun y => ?_⟩
  let u := s (B.rangeRestrict y)
  have hu : B u = B y :=
    congrArg Subtype.val (LinearMap.congr_fun hs' (B.rangeRestrict y))
  have he : B y x = root (B u u) :=
    (LinearMap.congr_fun hx (B y)).trans (LinearMap.congr_fun hf (B.rangeRestrict y))
  rw [hs.eq, he, root_sq, hu, hs.eq y u, hu]

end Two

end
end PhasePrices.Chain
