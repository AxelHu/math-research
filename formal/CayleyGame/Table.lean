import CayleyGame.Transfer
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # The Cayley table and its left cosets -/

namespace CayleyGame

inductive Row (H : Type*)
  | E (g : H)
  | O (g : H)
  deriving DecidableEq

open Row

variable {H : Type*} [Group H]

instance [Fintype H] : Finite (Row H) := by
  let f : H ⊕ H → Row H := Sum.elim E O
  apply Finite.of_surjective f
  rintro (g | g)
  · exact ⟨.inl g, rfl⟩
  · exact ⟨.inr g, rfl⟩

def question (a : H) : Row H → H
  | E g => g
  | O g => g * a

def translate (h : H) : Row H → Row H
  | E g => E (h*g)
  | O g => O (h*g)

instance leftAction (N : Subgroup H) : MulAction N (Row H) where
  smul n := translate n.val
  one_smul x := by
    change translate 1 x = x
    cases x <;> simp [translate]
  mul_smul n m x := by
    change translate (n.val * m.val) x = translate n.val (translate m.val x)
    cases x <;> simp [translate, mul_assoc]

lemma question_smul {N : Subgroup H} (n : N) (a : H) (x : Row H) :
    question a (n • x) = n.val * question a x := by
  change question a (translate _ _) = _
  cases x <;> simp [question, translate, mul_assoc]

lemma left_symmetries (N : Subgroup H) : Symmetries N (question (H := H)) :=
  fun n a x y h => by rw [question_smul, question_smul, h]

lemma same_coset {N : Subgroup H} [N.Normal] {x y : Row H} {a : H}
    (h : QuotientGroup.mk' N (question a x) = QuotientGroup.mk' N (question a y)) :
    ∃ n : N, question a (n • x) = question a y := by
  have hm : question a y * (question a x)⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, h,
        mul_inv_cancel]
  exact ⟨⟨_, hm⟩, by rw [question_smul]; exact inv_mul_cancel_right _ _⟩

/-- An exact multiple of the incidence vector, tested against every
integer function on the rows. -/
def Multiple [Fintype H] (k : ℕ) (v : List (Row H)) : Prop :=
  ∀ f : Row H → ℤ, alternating f v = (k : ℤ) * (∑ h, (f (E h) - f (O h)))

def Refutation [DecidableEq H] (v : List (Row H)) : Prop :=
  Cancels question v ∧ Odd (v.count (O 1))

end CayleyGame
