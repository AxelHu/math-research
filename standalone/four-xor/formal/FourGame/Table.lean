module

public import FourGame.Quadratic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two decompositions and the total multiplier

The left questions are the original coordinates on G × G. The right
questions can be arbitrary additive maps. We only need equality of the
two alternating parts on the full question space. All phases use
additive notation in the circle group.
-/

noncomputable section

namespace FourGame

variable {G X : Type*} [AddCommGroup G] [AddCommGroup X]

def pull (B : Pairing G) (L : X →+ G) : Pairing X where
  toFun x := (B (L x)).comp L
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp

theorem pull_apply (B : Pairing G) (L : X →+ G) (x y : X) :
    pull B L x y = B (L x) (L y) := rfl

def alt (B : Pairing G) (x y : G) := B x y - B y x

/-- The four chosen polarizations are unsigned. The two right signs
are introduced below, corresponding to conjugate local operations. -/
structure Table (G : Type*) [AddCommGroup G] where
  right₁ : (G × G) →+ G
  right₂ : (G × G) →+ G
  form : Fin 4 → Pairing G

namespace Table

variable (T : Table G)

def read : Fin 4 → (G × G) →+ G :=
  ![AddMonoidHom.fst G G, AddMonoidHom.snd G G, T.right₁, T.right₂]

def mult : Fin 4 → Pairing G := ![T.form 0, T.form 1, -T.form 2, -T.form 3]

def total : Pairing (G × G) := ∑ i, pull (T.mult i) (T.read i)

theorem total_apply (x y : G × G) :
    T.total x y = ∑ i, T.mult i (T.read i x) (T.read i y) := by
  simp only [total, AddMonoidHom.finsetSum_apply, pull_apply]

theorem total_four (x y : G × G) :
    T.total x y = T.form 0 x.1 y.1 + T.form 1 x.2 y.2 -
      T.form 2 (T.right₁ x) (T.right₁ y) - T.form 3 (T.right₂ x) (T.right₂ y) := by
  rw [total_apply, Fin.sum_univ_four, sub_eq_add_neg, sub_eq_add_neg]
  rfl

def Compatible : Prop := ∀ x y : G × G,
  alt (T.form 0) x.1 y.1 + alt (T.form 1) x.2 y.2 =
    alt (T.form 2) (T.right₁ x) (T.right₁ y) + alt (T.form 3) (T.right₂ x) (T.right₂ y)

theorem total_symmetric (h : T.Compatible) (x y : G × G) :
    T.total x y = T.total y x := by
  rw [total_four, total_four]
  have he := h x y
  unfold alt at he
  rw [← sub_eq_zero]
  apply Eq.trans _ (sub_eq_zero.mpr he)
  abel

theorem has_refinement (h : T.Compatible) : ∃ q, Refines T.total q :=
  exists_refinement _ (T.total_symmetric h)

theorem read_injective : Function.Injective (fun x => fun i => T.read i x) := by
  intro x y he
  exact Prod.ext (congrFun he 0) (congrFun he 1)

end Table

end FourGame
