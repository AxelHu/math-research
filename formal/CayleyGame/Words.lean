import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

/-! # Ordered cancellation and alternating products -/

namespace CayleyGame

variable {X Q G H : Type*}

/-- Obtain a word from the empty word by inserting adjacent matching letters. -/
inductive Erases (R : X → X → Prop) : List X → Prop
  | nil : Erases R []
  | insert (p s : List X) {x y : X} (h : R x y) :
      Erases R (p ++ s) → Erases R (p ++ x :: y :: s)

lemma Erases.even {R : X → X → Prop} {w : List X} (h : Erases R w) : Even w.length := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | insert p s _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k+1, ?_⟩
    simp only [List.length_append, List.length_cons] at hk ⊢
    omega

lemma Erases.map {R : X → X → Prop} {S : Q → Q → Prop} {w : List X}
    (h : Erases R w) (f : X → Q) (hf : ∀ x y, R x y → S (f x) (f y)) :
    Erases S (w.map f) := by
  induction h with
  | nil => exact .nil
  | insert p s he _ ih =>
    rw [List.map_append] at ih
    rw [List.map_append, List.map_cons, List.map_cons]
    exact .insert _ _ (hf _ _ he) ih

/-- The signed coordinate tested against an arbitrary integer function. -/
def alternating (f : X → ℤ) : List X → ℤ
  | [] => 0
  | x :: w => f x - alternating f w

lemma alternating_map (f : Q → ℤ) (a : X → Q) (w : List X) :
    alternating f (w.map a) = alternating (fun x => f (a x)) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, alternating, ih, alternating]

/-- A common offset in the coefficients vanishes on an even word. -/
lemma alternating_affine (f : X → ℤ) (a b : ℤ) (w : List X) (h : Even w.length) :
    alternating (fun x => a * f x + b) w = a * alternating f w := by
  induction w using List.twoStepInduction with
  | nil => simp [alternating]
  | singleton x => simp at h
  | cons_cons x y w ih =>
    have he : Even w.length := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using h
    rw [alternating, alternating, alternating, alternating, ih he]
    ring

variable [Group G] [Group H]

/-- Start with the positive sign, then alternate. This recursive form
evaluates a product with the required order even for nonabelian G. -/
def read (f : X → G) : Bool → List X → G
  | _, [] => 1
  | b, x :: w => (if b then f x else (f x)⁻¹) * read f (!b) w

lemma read_map (q : G →* H) (f : X → G) (b : Bool) (w : List X) :
    q (read f b w) = read (fun x => q (f x)) b w := by
  induction w generalizing b with
  | nil => simp [read]
  | cons x w ih => cases b <;> simp [read, ih]

lemma read_insert (f : X → G) {x y : X} (h : f x = f y) (b : Bool) (p s : List X) :
    read f b (p ++ x :: y :: s) = read f b (p ++ s) := by
  induction p generalizing b with
  | nil => cases b <;> simp [read, h]
  | cons z p ih => rw [List.cons_append, List.cons_append, read, read, ih]

lemma Erases.read_one {R : X → X → Prop} {w : List X} (h : Erases R w)
    (f : X → G) (hf : ∀ x y, R x y → f x = f y) (b : Bool) : read f b w = 1 := by
  induction h with
  | nil => rfl
  | insert p s he _ ih => rw [read_insert f (hf _ _ he), ih]

end CayleyGame
