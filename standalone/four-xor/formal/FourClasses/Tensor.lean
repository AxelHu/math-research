module

public import FourClasses.Cyclic

@[expose] public section

/-!
# Additive presentations of the balanced tensor and exterior squares

For the exterior square we kill every M^n x ⊗ x. In the balanced tensor
square this kills precisely the polynomial span of all diagonal tensors.
The same universal property is used for both presentations.
-/

noncomputable section
namespace FourClasses.Square

open FourGame

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

abbrev Words (G : Type*) := FreeAddCommGroup (G × G)

def letter (x y : G) : Words G := FreeAddCommGroup.of (x,y)

inductive Relation (D : Diagonal G) (w : Bool) : Words G → Prop
  | left (x y z : G) : Relation D w (letter (x+y) z - (letter x z + letter y z))
  | right (x y z : G) : Relation D w (letter x (y+z) - (letter x y + letter x z))
  | move (x y : G) : Relation D w (letter (D.M x) y - letter x (D.M y))
  | diagonal (h : w = true) (n : ℕ) (x : G) : Relation D w (letter (D.M^[n] x) x)

def rels (D : Diagonal G) (w : Bool) : AddSubgroup (Words G) :=
  AddSubgroup.closure {x | Relation D w x}

abbrev Space (D : Diagonal G) (w : Bool) := Words G ⧸ rels D w

def proj (D : Diagonal G) (w : Bool) : Words G →+ Space D w :=
  QuotientAddGroup.mk' _

variable {D : Diagonal G} {w : Bool}

theorem kills {r : Words G} (hr : Relation D w r) : proj D w r = 0 :=
  (QuotientAddGroup.eq_zero_iff (N := rels D w) r).mpr (AddSubgroup.subset_closure hr)

def pure (D : Diagonal G) (w : Bool) : G →+ G →+ Space D w := by
  have h₁ (x y z : G) :
      proj D w (letter (x+y) z) = proj D w (letter x z) + proj D w (letter y z) := by
    have h := kills (Relation.left (D := D) (w := w) x y z)
    rwa [map_sub,map_add,sub_eq_zero] at h
  have h₂ (x y z : G) :
      proj D w (letter x (y+z)) = proj D w (letter x y) + proj D w (letter x z) := by
    have h := kills (Relation.right (D := D) (w := w) x y z)
    rwa [map_sub,map_add,sub_eq_zero] at h
  exact AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => proj D w (letter x y)) (h₂ x))
    (fun x y => AddMonoidHom.ext (h₁ x y))

theorem move (D : Diagonal G) (w : Bool) (x y : G) :
    pure D w (D.M x) y = pure D w x (D.M y) := by
  have h := kills (Relation.move (D := D) (w := w) x y)
  rw [map_sub,sub_eq_zero] at h
  exact h

theorem move_power (D : Diagonal G) (w : Bool) (n : ℕ) (x y : G) :
    pure D w (D.M^[n] x) y = pure D w x (D.M^[n] y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',move,ih,Function.iterate_succ_apply]

theorem diagonal (D : Diagonal G) (n : ℕ) (x : G) : pure D true (D.M^[n] x) x = 0 :=
  kills (Relation.diagonal (D := D) rfl n x)

structure Valid (D : Diagonal G) (w : Bool) (B : G →+ G →+ H) : Prop where
  balanced : ∀ x y, B (D.M x) y = B x (D.M y)
  diagonal : w = true → ∀ n x, B (D.M^[n] x) x = 0

variable {B : G →+ G →+ H}

def wordMap (B : G →+ G →+ H) : Words G →+ H :=
  FreeAddCommGroup.lift fun p : G × G => B p.1 p.2

theorem eval_letter (B : G →+ G →+ H) (x y : G) : wordMap B (letter x y) = B x y :=
  FreeAddCommGroup.lift_apply_of _ _

theorem descends (hb : Valid D w B) : rels D w ≤ (wordMap B).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro r hr
  change wordMap B r = 0
  cases (show Relation D w r from hr) with
  | left x y z => rw [map_sub,map_add,eval_letter,eval_letter,eval_letter,
      map_add,AddMonoidHom.add_apply,sub_self]
  | right x y z => rw [map_sub,map_add,eval_letter,eval_letter,eval_letter,map_add,sub_self]
  | move x y => rw [map_sub,eval_letter,eval_letter,hb.balanced,sub_self]
  | diagonal h n x => rw [eval_letter,hb.diagonal h]

def descend (hb : Valid D w B) : Space D w →+ H :=
  QuotientAddGroup.lift _ (wordMap B) (descends hb)

theorem descend_pure (hb : Valid D w B) (x y : G) : descend hb (pure D w x y) = B x y :=
  eval_letter B x y

theorem generated {p q : Space D w →+ H} (h : ∀ x y, p (pure D w x y) = q (pure D w x y)) :
    p = q := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨z,rfl⟩ := (QuotientAddGroup.mk'_surjective (rels D w)) t
  induction z using FreeAddCommGroup.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | of z => exact h z.1 z.2
  | neg z ih => rw [map_neg,map_neg,map_neg,ih]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

end FourClasses.Square
end
