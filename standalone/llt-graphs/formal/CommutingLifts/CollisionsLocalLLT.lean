module
public import CommutingLifts.CollisionsFrob
public import CommutingLifts.CollisionsReconstruct

/-!
# Single and pair scores for the original restricted LLT polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Bridge Cumulants.Alternant Polynomial
variable {g} (D : g.Setting s) (π : Part s)

/-- All selected diagram labels are in a common color block. -/
def Joined := ∀ i j, p i → p j → π (D.c i) (D.c j)

omit [Fintype T] in
theorem joined_site (i : T) : Joined (site i) D ⊥ := by
  intro a b ha hb
  exact congrArg D.c ((show a = i from ha).trans (show b = i from hb).symm)

omit [Fintype T] in
theorem joined_pair (e : Edge T) : Joined (pair e) D (onePair D.c e) := by
  intro i j hi hj
  rw [onePair,merge_iff]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp

omit [Fintype T] in
theorem joined_top : Joined p D ⊤ := fun _ _ _ _ => trivial

theorem value (h : Joined p D π) {m : ℕ} (w : g.Region p → Fin m) :
    (restrict p D).value π w = D.term w := by
  rw [Grid.Setting.value,valid,Grid.Setting.term]
  congr 2
  apply sum_congr rfl
  intro e _
  rw [ite_eq_left (show π ((restrict p D).c e.val.1) ((restrict p D).c e.val.2) from
    h _ _ e.val.1.property e.val.2.property),← Grid.inv_eq,inv]
  rfl

theorem local_character (h : Joined p D π) (m : ℕ) :
    Regular.character (restrict p D) π m = D.llt p m := by
  rw [Regular.character,Grid.Setting.llt,enumerate,enumerate]
  apply sum_congr (univ_eq _ _)
  intro w _
  rw [value p D π h]

variable {K : Type*} [Field K] [CharZero K]

theorem local_score (hc : Function.Injective D.c) (h : Joined p D π)
    {u : T → K} (hu : Function.Injective u) (n : ℕ) {m : ℕ} (a : Fin m → ℕ) :
    Cumulative.through n (schurCoeff a (D.llt p m)) =
    Types.score (Regular.fiber (restrict p D) (inj p D hc) π (u ∘ Subtype.val) n) a := by
  rw [← local_character p D π h]
  exact Regular.schur _ _ _ _ _ (regular_restrict p D π (generic_point D hu π)) a

theorem local_ungraded (hc : Function.Injective D.c) (h : Joined p D π)
    {u : T → K} (hu : Function.Injective u) {m : ℕ} (a : Fin m → ℕ) :
    (schurCoeff a (D.llt p m)).eval 1 =
    Types.score (Regular.fiber (restrict p D) (inj p D hc) ⊥ (u ∘ Subtype.val) 0) a := by
  rw [← local_character p D π h]
  exact Regular.value_one _ _ _ _ (regular_restrict p D π (generic_point D hu π)) a

end Split

end Collisions

end
end CommutingLifts
