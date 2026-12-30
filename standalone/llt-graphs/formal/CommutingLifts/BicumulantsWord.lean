module
public import CommutingLifts.BicumulantsGridFactor

/-!
# Label monomials with prescribed allocations to subdiagrams
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

/-- A monomial on a fixed distribution of labels among the diagrams. -/
structure Word (B G : Type*) where
  whereTo : B → G
  exp : B → Bi

namespace Word

open Equiv Matrix
variable {B G R : Type*} [CommRing R] [Fintype B] (X Y : B → R)
  (u v : Word B G) (p q : B → G)

def wt := ∑ i, u.exp i

theorem wt_total : total u.wt = Packed.size u.exp := by
  simp only [wt,total,Packed.size,Prod.fst_sum,Prod.snd_sum,sum_add_distrib]

def act (σ : Perm B) : Word B G := ⟨u.whereTo ∘ σ,u.exp ∘ σ⟩

theorem wt_act (σ : Perm B) : (u.act σ).wt = u.wt := Equiv.sum_comp σ u.exp

def plus : Word B G := ⟨u.whereTo,fun i => u.exp i + v.exp i⟩

theorem wt_plus : (u.plus v).wt = u.wt + v.wt := sum_add_distrib

/-- σ sends each box to its label. -/
def eval (σ : Perm B) : R :=
  if ∀ i, u.whereTo (σ i) = p i then
    ∏ i, X i ^ (u.exp (σ i)).1 * Y i ^ (u.exp (σ i)).2
  else 0

theorem eval_act (g σ : Perm B) :
    (u.act g).eval X Y p σ = u.eval X Y p (g * σ) := rfl

theorem eval_mul (f : G → G) (h : ∀ i, q i = f (p i)) (σ : Perm B) :
    u.eval X Y p σ * v.eval X Y q σ =
      if v.whereTo = f ∘ u.whereTo then (u.plus v).eval X Y p σ else 0 := by
  by_cases ha : ∀ i, u.whereTo (σ i) = p i
  · have he : (∀ i, v.whereTo (σ i) = q i) ↔ v.whereTo = f ∘ u.whereTo := by
      constructor
      · intro hv
        funext i
        obtain ⟨j,rfl⟩ := σ.surjective i
        rw [hv,h,Function.comp_apply,ha]
      · intro hv i
        rw [hv,Function.comp_apply,ha,h]
    rw [eval,eval,eval,ite_eq_left ha,ite_eq_left
      (show ∀ i, (u.plus v).whereTo (σ i) = p i from ha)]
    simp only [he]
    split
    · rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [plus,Prod.fst_add,Prod.snd_add,pow_add,pow_add]
      ring
    · rw [mul_zero]
  · rw [eval,eval,eval,ite_eq_right ha,zero_mul,ite_eq_right
      (show ¬∀ i, (u.plus v).whereTo (σ i) = p i from ha),ite_self]

theorem eval_mul_self (σ : Perm B) :
    u.eval X Y p σ * v.eval X Y p σ =
      if v.whereTo = u.whereTo then (u.plus v).eval X Y p σ else 0 := by
  exact u.eval_mul X Y v p p id (fun _ => rfl) σ

end Word

namespace Packed

open Matrix
variable {B G R : Type*} [CommRing R] [Fintype B] (D : Packed B G)
  (x y : G → ℕ → R)

open Equiv

theorem word_raw (X Y : B → R)
    (hx : ∀ i, X i = x (D.tag i) (D.pos i).1)
    (hy : ∀ i, Y i = y (D.tag i) (D.pos i).2)
    (u : Word B G) (σ : Perm B) :
    u.eval X Y D.tag σ = ∏ i, D.raw x y u.whereTo u.exp (σ i) i := by
  unfold Word.eval
  split
  · rename_i h
    apply prod_congr rfl
    intro i _
    rw [raw,of_apply,slot,ite_eq_left (h i),h,hx,hy]
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    rw [raw,of_apply,slot,ite_eq_right hi]

end Packed

end Bicumulants

end
end CommutingLifts
