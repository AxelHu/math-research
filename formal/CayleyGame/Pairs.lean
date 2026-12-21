import CayleyGame.Words
import Mathlib.Tactic.LinearCombination

/-! # Signed ordered pairs and their cancellation laws -/

namespace CayleyGame

variable {X : Type*}

/-- Sum of eps(i) eps(j) f(x_i) g(x_j) over strictly ordered pairs.
Deleting the first letter reverses all remaining signs. -/
def mixed (f g : X → ℤ) : List X → ℤ
  | [] => 0
  | x :: w => mixed f g w - f x * alternating g w

lemma alternating_add (f g : X → ℤ) (w : List X) :
    alternating (fun x => f x + g x) w = alternating f w + alternating g w := by
  induction w with
  | nil => simp [alternating]
  | cons x w ih => simp only [alternating, ih]; ring

lemma mixed_add_left (f g h : X → ℤ) (w : List X) :
    mixed (fun x => f x + g x) h w = mixed f h w + mixed g h w := by
  induction w with
  | nil => simp [mixed]
  | cons x w ih => simp only [mixed, ih]; ring

lemma mixed_add_right (f g h : X → ℤ) (w : List X) :
    mixed h (fun x => f x + g x) w = mixed h f w + mixed h g w := by
  induction w with
  | nil => simp [mixed]
  | cons x w ih => simp only [mixed, ih, alternating_add]; ring

lemma mixed_map {Y : Type*} (f g : Y → ℤ) (a : X → Y) (w : List X) :
    mixed f g (w.map a) = mixed (fun x => f (a x)) (fun x => g (a x)) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, mixed, ih, alternating_map, mixed]

lemma mixed_swap (f g : X → ℤ) (h : ∀ x, f x * g x = 0) (w : List X) :
    mixed f g w + mixed g f w = alternating f w * alternating g w := by
  induction w with
  | nil => simp [mixed, alternating]
  | cons x w ih =>
    simp only [mixed, alternating]
    linear_combination ih - h x

private lemma alt_insert (f : X → ℤ) (p s : List X) (x : X) :
    alternating f (p ++ x :: x :: s) = alternating f (p ++ s) := by
  induction p with
  | nil => simp [alternating]
  | cons y p ih => rw [List.cons_append, List.cons_append, alternating, alternating, ih]

private lemma mixed_insert (f g : X → ℤ) (p s : List X) (x : X) :
    mixed f g (p ++ x :: x :: s) = mixed f g (p ++ s) - f x * g x := by
  induction p with
  | nil => simp only [List.nil_append, mixed, alternating]; ring
  | cons y p ih =>
    rw [List.cons_append, List.cons_append, mixed, mixed, ih, alt_insert]
    ring

lemma Erases.signed_zero {w : List X} (h : Erases Eq w) (f : X → ℤ) : alternating f w = 0 := by
  induction h with
  | nil => rfl
  | insert _ _ he _ ih => subst_vars; rw [alt_insert, ih]

lemma Erases.mixed_zero {w : List X} (h : Erases Eq w) (f g : X → ℤ)
    (hg : ∀ x, f x * g x = 0) : mixed f g w = 0 := by
  induction h with
  | nil => rfl
  | insert _ _ he _ ih => subst_vars; rw [mixed_insert, hg, ih, sub_zero]

def delta [DecidableEq X] (x : X) (y : X) : ℤ := if y = x then 1 else 0

lemma delta_disjoint [DecidableEq X] {x y : X} (h : x ≠ y) (z : X) :
    delta x z * delta y z = 0 := by
  by_cases hz : z = x
  · simp [delta, hz, h]
  · simp [delta, hz]

end CayleyGame
