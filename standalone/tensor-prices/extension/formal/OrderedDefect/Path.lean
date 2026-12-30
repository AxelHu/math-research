module

public import OrderedPhases.Words

@[expose] public section

/-!
# A two-coordinate test for free cancellation

A letter translates the first coordinate and increments the second by a
function of the letter and the starting point. In an alternating word the
two contributions of each pair are evaluated at the same intermediate point.
-/

namespace OrderedPhases.Defect

open Finset

variable {X J D A B A' B' : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']

lemma signed_cons (h : X → A) (a : X × X) (w : Word X) :
    signed h (a::w) = h a.1 - h a.2 + signed h w := rfl

lemma signed_map (φ : A →+ A') (h : X → A) (w : Word X) :
    signed (fun x => φ (h x)) w = φ (signed h w) := by
  induction w with
  | nil => exact (map_zero φ).symm
  | cons a w ih => rw [signed_cons, signed_cons h, ih, map_add, map_sub]

lemma signed_sum {I : Type*} (s : Finset I) (h : I → X → A) (w : Word X) :
    signed (fun x => ∑ i ∈ s, h i x) w = ∑ i ∈ s, signed (h i) w := by
  induction w with
  | nil => simp [signed]
  | cons a w ih => simp only [signed_cons, ih, sum_add_distrib, sum_sub_distrib]

/-- Net change of the second coordinate when reading from right to left. -/
def walk (h : X → A) (C : X → A → B) : Word X → B
  | [] => 0
  | a::w =>
    let z := signed h w - h a.2
    C a.1 z - C a.2 z + walk h C w

/-- The transformation assigned to one generator. -/
def move (h : A) (C : A → B) : Equiv.Perm (A × B) where
  toFun z := (h + z.1, C z.1 + z.2)
  invFun z := (z.1 - h, z.2 - C (z.1 - h))
  left_inv := by
    rintro ⟨u,v⟩
    simp
  right_inv := by
    rintro ⟨u,v⟩
    simp

lemma read_move (h : X → A) (C : X → A → B) (w : Word X) :
    readWord (fun x => move (h x) (C x)) w (0,0) = (signed h w, walk h C w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (move (h a.1) (C a.1))
      ((move (h a.2) (C a.2))⁻¹ (readWord (fun x => move (h x) (C x)) w (0,0))) = _
    rw [ih, signed_cons, walk]
    change (h a.1 + (signed h w - h a.2),
      C a.1 (signed h w - h a.2) + (walk h C w - C a.2 (signed h w - h a.2))) = _
    simp [sub_eq_add_neg, add_comm, add_assoc]

lemma walk_vanishes {L : J → X → D} {w : Word X} (hc : Cancels L w)
    (j : J) (h : D → A) (C : D → A → B) :
    walk (fun x => h (L j x)) (fun x => C (L j x)) w = 0 := by
  have e := read_move (fun x => h (L j x)) (fun x => C (L j x)) w
  rw [hc.read j (fun d => move (h d) (C d))] at e
  exact congrArg Prod.snd e.symm

lemma walk_pull (φ : A →+ A') (h : X → A) (C : X → A' → B) (w : Word X) :
    walk (fun x => φ (h x)) C w = walk h (fun x z => C x (φ z)) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [walk, signed_map, map_sub, ih]

lemma walk_map (φ : B →+ B') (h : X → A) (C : X → A → B) (w : Word X) :
    walk h (fun x z => φ (C x z)) w = φ (walk h C w) := by
  induction w with
  | nil => exact (map_zero φ).symm
  | cons a w ih => simp only [walk, map_add, map_sub, ih]

lemma walk_sum {I : Type*} (s : Finset I) (h : X → A)
    (C : I → X → A → B) (w : Word X) :
    walk h (fun x z => ∑ i ∈ s, C i x z) w = ∑ i ∈ s, walk h (C i) w := by
  induction w with
  | nil => simp [walk]
  | cons a w ih => simp only [walk, sum_add_distrib, sum_sub_distrib, ih]

lemma walk_neg (h : X → A) (C : X → A → B) (w : Word X) :
    walk h (fun x z => -C x z) w = -walk h C w := by
  induction w with
  | nil => simp [walk]
  | cons a w ih =>
    simp only [walk, ih, sub_eq_add_neg, neg_add, neg_neg]

end OrderedPhases.Defect
