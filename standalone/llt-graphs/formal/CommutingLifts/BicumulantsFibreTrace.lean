module
public import CommutingLifts.BicumulantsAllocations
public import CommutingLifts.BicumulantsMinors

/-!
# The apolar pairing factors on each prescribed allocation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres

/-- Coefficient pairing of the bivariate alternant for one lower ideal,
in ordinary monomials. The product of factorials on the boxes is suppressed. -/
def apolar {J : Type*} [Fintype J] (e u v : J → Bi) : ℤ :=
  ∑ σ : Perm J, if ∀ i, u (σ i) + v (σ i) = e i then (Perm.sign σ : ℤ) else 0

theorem pieces_trace {G : Type*} {J : G → Type*} [Fintype G] [∀ g, Fintype (J g)]
    (e u v : ∀ g, J g → Bi) :
    (∏ g, apolar (e g) (u g) (v g)) =
      ∑ τ : ∀ g, Perm (J g), if ∀ g i, u g (τ g i) + v g (τ g i) = e g i
        then (∏ g, (Perm.sign (τ g) : ℤ)) else 0 := by
  unfold apolar
  refine (Fintype.prod_sum (κ := fun g => Perm (J g))
    (fun g σ => if ∀ i, u g (σ i) + v g (σ i) = e g i then
      (Perm.sign σ : ℤ) else 0)).trans ?_
  apply sum_congr rfl
  intro τ _
  exact Fintype.prod_ite_zero

namespace Packed
variable {B G : Type*} [Fintype B] [Fintype G] (D : Packed B G)

def inside (g : G) (i : Piece D.tag g) := D.pos i.val

abbrev Powers := ∀ g : G, Piece D.tag g → Bi

def combined (u : D.Powers) (i : B) : Bi := u (D.tag i) ⟨i,rfl⟩

omit [Fintype B] [Fintype G] in
theorem restrict (u : D.Powers) {g : G} (i : Piece D.tag g) :
    D.combined u i.val = u g i := by
  rcases i with ⟨i,rfl⟩
  rfl

def assign (a : Allocation D.tag) (u : D.Powers) : Word B G :=
  ⟨a.val, fun i => D.combined u ((place D.tag a)⁻¹ i)⟩

omit [Fintype B] [Fintype G] in
theorem on_fibres (u v : D.Powers) (τ : Internal D.tag) :
    (∀ i, D.combined u (pack D.tag τ i) + D.combined v (pack D.tag τ i) = D.pos i) ↔
    ∀ g (i : Piece D.tag g), u g (τ g i) + v g (τ g i) = D.inside g i := by
  constructor
  · intro h g i
    simpa only [on_piece,D.restrict,inside] using h i.val
  · intro h i
    rw [pack_apply,D.restrict,D.restrict]
    exact h _ ⟨i,rfl⟩

theorem product_trace (u v : D.Powers) :
    (∏ g, apolar (D.inside g) (u g) (v g)) =
      ∑ τ : Internal D.tag, if ∀ i, D.combined u (pack D.tag τ i) +
        D.combined v (pack D.tag τ i) = D.pos i then (Perm.sign (pack D.tag τ) : ℤ) else 0 := by
  refine (pieces_trace (J := Piece D.tag) D.inside u v).trans ?_
  refine sum_congr ?_ ?_
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  intro τ _
  simp only [D.on_fibres,Fibres.sign,Units.coe_prod]
  split_ifs
  · apply prod_congr rfl
    intro g _
    congr!
  · rfl

theorem same (a : Allocation D.tag) (u v : D.Powers) :
    D.blank.top (D.assign a u) (D.assign a v) =
      (Perm.sign (place D.tag a) : ℤ) * ∏ g, apolar (D.inside g) (u g) (v g) := by
  rw [D.product_trace,Finset.mul_sum,Board.top,ite_eq_left (by rfl)]
  symm
  apply Fintype.sum_of_injective (fun τ => place D.tag a * pack D.tag τ)
    (fun _ _ he => pack_injective _ (mul_left_cancel he))
  · intro σ hσ
    split
    · rename_i h
      exact False.elim (hσ (preimage D.tag a σ fun i => (h i).1))
    · rfl
  · intro τ
    simp only [blank,assign,Word.plus,Perm.mul_apply,place_spec,keeps D.tag,
      Perm.sign_mul,Units.val_mul]
    simp
end Packed

end Bicumulants

end
end CommutingLifts
