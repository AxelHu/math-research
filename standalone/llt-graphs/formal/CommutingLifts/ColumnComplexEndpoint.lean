module
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Basic

/-!
# The endpoint calculation as signed multisets of formal monomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ColumnComplex

open Finset
open scoped Classical

namespace Endpoint

abbrev Word := List ℕ

/-- A term has sign, power of q, and a basis element. -/
abbrev Term (α : Type) := Bool × ℕ × α

def signed (c : Term α) (f : α → List (Term β)) : List (Term β) :=
  (f c.2.2).map fun u => (xor c.1 u.1, c.2.1 + u.2.1, u.2.2)

def cross (a b : ℕ) : List (Term Word) :=
  if a < b then [(false, 1, [b,a])]
  else if a = b then [(false, 0, [a,b])]
  else [(false, 0, [b,a]), (false, 0, [a,b]), (true, 1, [a,b])]

def crossAt (i : ℕ) (w : Word) : List (Term Word) :=
  match w.drop i with
  | a :: b :: tail => (cross a b).map fun u => (u.1, u.2.1, w.take i ++ u.2.2 ++ tail)
  | _ => []

def applySteps (steps : List ℕ) (v : List (Term Word)) : List (Term Word) :=
  steps.foldl (fun p i => p.flatMap fun c => signed c (crossAt i)) v

/-- Input heights, before the unit increment on each left column. -/
def pairs : Word → Word → List (Term Word)
  | [], [] => [(false, 0, [])]
  | a :: l, b :: r =>
      (pairs l r).flatMap fun u =>
        [(u.1,u.2.1,b :: (a+1) :: u.2.2), (!u.1,u.2.1+1,(a+1) :: b :: u.2.2)]
  | _, _ => []

def rises : Word → ℕ
  | [] => 0
  | a :: l => (l.filter (a < ·)).length + rises l

/-- The two actual multisets of chosen heights in decreasing order. -/
abbrev Key := Word × Word

def place (a : ℕ) : Word → Word
  | [] => [a]
  | b :: t => if b ≤ a then a :: b :: t else b :: place a t

def sorted (l : Word) := l.foldr place []

def readBlocks (d : ℕ) (w : Word) : List (Term Key) :=
  let x := w.take d
  let y := w.drop d
  let left := sorted ((x.filter (· > d)).map Nat.pred)
  let right := sorted (y.filter (· ≤ d))
  [(false, rises x + rises y, left, right)]

def result (l r : Word) : List (Term Key) :=
  let d := l.length
  let braid := if d = 3 then [3,1,2] else [1]
  (applySteps braid (pairs l r)).flatMap fun u => signed u (readBlocks d)

def tieBefore (l : Word) (i : ℕ) := ((l.take i).filter (· == l[i]!)).length
def tieAfter (l : Word) (i : ℕ) := ((l.drop (i+1)).filter (· == l[i]!)).length

def interval (l r : Word) (i j : ℕ) (dual : Bool) : List (Term Key) :=
  let exp := if dual then 5 + tieBefore r i + tieAfter l j
             else l.length + tieBefore l i + tieAfter r j
  let key : Key := if dual then (l.eraseIdx j, r.eraseIdx i) else ([l[i]!], [r[j]!])
  (!dual, exp, key) :: (if i < j then [(dual, exp+1, key)] else [])

def table (l r : Word) : List (Term Key) :=
  let d := l.length
  let outer : List (Term Key) := [(false,0,[],[]), (d == 3, d*(d+1)/2, l,r)]
  outer ++ (List.range d).flatMap fun j =>
    (List.range (j+1)).flatMap fun i =>
      interval l r i j false ++ (if d = 3 then interval l r i j true else [])

def residual (l r : Word) : List (Term Key) :=
  result l r ++ (table l r).map (fun t => (!t.1, t.2))

def pos (v : List (Term α)) (b : Bool) := (v.filter (fun t => t.1 == b)).map Prod.snd

def agrees (l r : Word) : Prop :=
  (pos (residual l r) false).Perm (pos (residual l r) true)

instance (l r : Word) : Decidable (agrees l r) := by unfold agrees; infer_instance

set_option maxHeartbeats 3000000 in
theorem two_strict : agrees [4,3] [2,1] := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem three_strict : agrees [6,5,4] [3,2,1] := by decide +kernel

end Endpoint

end ColumnComplex

end
end CommutingLifts
