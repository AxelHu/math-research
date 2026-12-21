import KleinGame.Game

/-!
# Isolating a local operator by a signed sequence of clauses

Digits 0 through 3 denote E rows. Digits 4 through 7 denote O rows.
The certificates are verified by deleting adjacent equal questions.
The tables are finite, with no numerical matrix arithmetic.
-/

namespace KleinGame.Lower

def push (s : Q) : List Q → List Q
  | [] => [s]
  | t :: l => if s = t then l else s :: t :: l

def reduce : List Q → List Q
  | [] => []
  | s :: w => push s (reduce w)

def read {G : Type} [Monoid G] (A : Q → G) (w : List Q) := (w.map A).prod

section Reading

variable {G : Type} [Monoid G] (A : Q → G) (hA : ∀ s, A s * A s = 1)

theorem read_append (w u : List Q) : read A (w ++ u) = read A w * read A u := by
  simp [read]

include hA

theorem read_push (s : Q) (w : List Q) : read A (push s w) = A s * read A w := by
  cases w with
  | nil => simp [read, push]
  | cons t w =>
    by_cases he : s = t
    · simp [he, push, read, ← mul_assoc, hA]
    simp [he, push, read]

theorem read_reduce (w : List Q) : read A (reduce w) = read A w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [reduce, read_push A hA, ih]
    rfl

theorem read_reverse (w : List Q) : read A w * read A w.reverse = 1 := by
  induction w with
  | nil => simp [read]
  | cons s w ih =>
    rw [List.reverse_cons, read_append]
    change A s * read A w * (read A w.reverse * (A s * 1)) = 1
    rw [mul_one, mul_assoc, ← mul_assoc (read A w), ih, one_mul, hA]

end Reading

def shiftRow (i : Q) (r : Fin 8) : Row :=
  if r.val < 4 then (false, Fin.ofNat 4 r.val)
  else (true, xor (Fin.ofNat 4 r.val) i)

def columns (i : Q) (w : List (Fin 8)) (j : Q) : List Q :=
  w.map (fun r => ask (shiftRow i r) j)

def oddBit : List Row → Bool
  | [] => false
  | x :: w => if x = (true, 0) then !(oddBit w) else oddBit w

abbrev Isolates (w : List (Fin 8)) (s : Bool) (u : List Q) : Prop :=
  ∀ i : Q, oddBit (w.map (shiftRow i)) = s ∧
    ∀ j : Q, reduce (columns i w j) = if j = i then reduce u else []

def basic (s : Q) : List Q := [s,0]

def comm (u v : List Q) := u ++ v ++ u.reverse ++ v.reverse

def core := comm (basic 1) (basic 2)

def witness0 : List (Fin 8) := [0, 4, 1, 0, 2, 5, 0, 6, 3, 7, 1, 4, 6, 1, 4, 6]
def witness1 : List (Fin 8) := [1, 0, 6, 1, 0, 6, 1, 4, 6, 0, 1, 6, 0, 1, 4, 1]
def witness2 : List (Fin 8) := [1, 4, 2, 1, 6, 4, 1, 6, 4, 2, 6, 1, 4, 6]
def witness3 : List (Fin 8) := [1, 4, 2, 1, 4, 2, 3, 4, 2, 4, 1, 2, 4, 1, 4, 3]

theorem square_word : Isolates witness0 true (core ++ core) := by decide +kernel

theorem first_word : Isolates witness1 false (comm core (basic 1)) := by decide +kernel

theorem second_word : Isolates witness2 false (comm core (basic 2)) := by decide +kernel

theorem third_word : Isolates witness3 false (comm core (basic 3)) := by decide +kernel

end KleinGame.Lower
