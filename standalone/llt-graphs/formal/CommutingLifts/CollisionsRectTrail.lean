module
public import CommutingLifts.CollisionsRectUnit

/-!
# Factoring a path into a shorter path and its final strip
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


def Good (p : Fin (n+1) → Shape b c) (u v : Shape b c) : Prop :=
  p 0 = u ∧ p (Fin.last n) = v ∧ ∀ i : Fin n, Step (p i.castSucc) (p i.succ)

abbrev Trail (n : ℕ) (u v : Shape b c) := {p : Fin (n+1) → Shape b c // Good p u v}

variable {u v w : Shape b c}

def extend (p : Trail n u w) (h : Step w v) : Trail (n+1) u v := by
  let q := Fin.snoc (α := fun _ => Shape b c) p.val v
  have he (i : Fin (n+1)) : q i.castSucc = p.val i := by simp only [q,Fin.snoc_castSucc]
  have hl : q (Fin.last (n+1)) = v := by simp only [q,Fin.snoc_last]
  refine ⟨q,(he 0).trans p.property.1,hl,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [he,p.property.2.1,Fin.succ_last,hl]
    exact h
  · rw [he,Fin.succ_castSucc,he]
    exact p.property.2.2 j

def initial (p : Trail (n+1) u v) :
    (w : {w : Shape b c // Step w v}) × Trail n u w.val := by
  let q := fun i : Fin (n+1) => p.val i.castSucc
  have h : Step (q (Fin.last n)) v := by
    have hs := p.property.2.2 (Fin.last n)
    rw [Fin.succ_last,p.property.2.1] at hs
    exact hs
  exact ⟨⟨_,h⟩,q,p.property.1,rfl,fun i => p.property.2.2 i.castSucc⟩

def unroll (n : ℕ) (u v : Shape b c) :
    ((w : {w : Shape b c // Step w v}) × Trail n u w.val) ≃ Trail (n+1) u v where
  toFun p := extend p.2 p.1.property
  invFun p := initial p
  left_inv := by
    rintro ⟨⟨w,hw⟩,⟨p,hp⟩⟩
    have h : p (Fin.last n) = w := hp.2.1
    apply Sigma.ext (Subtype.ext (by dsimp only [initial,extend]; rw [Fin.snoc_castSucc,h]))
    have eq {i j : {w : Shape b c // Step w v}} (a : Trail n u i.val) (b : Trail n u j.val)
        (hij : i.val = j.val) (hab : a.val = b.val) : HEq a b := by
      cases Subtype.ext hij
      exact heq_of_eq (Subtype.ext hab)
    apply eq
    · dsimp only [initial,extend]
      rw [Fin.snoc_castSucc,h]
    · funext i
      exact Fin.snoc_castSucc (α := fun _ => Shape b c) v p i
  right_inv := by
    intro p
    apply Subtype.ext
    change Fin.snoc (α := fun _ => Shape b c) (Fin.init p.val) v = p.val
    exact (congrArg (Fin.snoc (α := fun _ => Shape b c) (Fin.init p.val))
      p.property.2.1.symm).trans (Fin.snoc_init_self _)

def emission (x : Fin n → R) (p : Trail n u v) : R :=
  ∏ i : Fin n, x i ^ (area (p.val i.succ) - area (p.val i.castSucc))

theorem last_weight (x : Fin (n+1) → R) (p : Trail n u w) (h : Step w v) :
    emission x (extend p h) =
      emission (x ∘ Fin.castSucc) p * x (Fin.last n) ^ (area v - area w) := by
  rw [emission,Fin.prod_univ_castSucc,emission]
  simp only [extend,Fin.succ_last,Fin.snoc_last,Fin.succ_castSucc,Fin.snoc_castSucc,
    p.property.2.1,Function.comp_apply]

end Rect

end Collisions

end
end CommutingLifts
