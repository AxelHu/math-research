import Mathlib.Data.Fin.VecNotation
import PrimeObstruction.FourParity

noncomputable section
namespace PrimeObstruction.Integral.Four

open Finset Sum

def push (a : Row) (u : Terms) : Terms := u.map (a :: ·)

private def branch (x : Row) (s : Term) (g : Term → Terms) : Term → Terms
  | [] => [x::s]
  | y::t => push x (g (y::t)) ++ push y (branch x s g t) ++
      if x = y then push x (g t) else []

/-- All ordered interleavings, with a merger allowed at equal letters. -/
def braid : Term → Term → Terms
  | [] => fun t => [t]
  | x::s => branch x s (braid s)

lemma braid_step (x y : Row) (s t : Term) :
    braid (x::s) (y::t) = push x (braid s (y::t)) ++ push y (braid (x::s) t) ++
      if x = y then push x (braid s t) else [] := rfl

abbrev Assignment := Fin 4 → Fin 4
abbrev Probe := List (Fin 4)

/-- The two rows read at position i are Eᵢ and O_{π(i)}. -/
def expand (π : Assignment) : Probe → Terms
  | [] => [[]]
  | i::s => push (inl i) (expand π s) ++ push (inr (π i)) (expand π s)

abbrev Factor := Term × Term

def factors (u v : Fin 4) : List Factor :=
  let x : Row := inl 1
  let y : Row := inl 2
  let z : Row := inl 3
  let a : Row := inr u
  let b : Row := inr v
  [([x,a],[y,b]), ([x,a],[z,b]), ([y,a],[z,b]),
   ([x],[y,a,b]), ([x],[z,a,b]), ([y],[z,a,b]),
   ([b],[a,z,y]), ([a],[y,a,b]), ([y],[a,a,b]), ([y],[a,b]), ([b],[z,a,a]), ([a],[a,b,b])]

def products (u v : Fin 4) : List Factor :=
  ([inr u, inr u], [inr v, inr v]) :: (factors u v ++ factors v u)

def right : Terms :=
  (products 1 2 ++ products 1 3 ++ products 2 3).flatMap fun z => braid z.1 z.2

abbrev Test := Assignment × List Probe

def block (a b c : Fin 4) : List Test :=
  [(![a,0,b,c], [[1,2,2,3], [1,3,3,2], [3,2,2], [3,3,2,2]]),
   (![a,b,0,c], [[2,1,3,1], [2,3,3,1]]),
   (![a,b,c,0], [[3,1,2,1], [3,2,2,1]])]

def tests : List Test :=
  block 1 2 3 ++ block 1 3 2 ++ block 2 1 3 ++
    block 2 3 1 ++ block 3 1 2 ++ block 3 2 1

def left : Terms := tests.flatMap fun z => z.2.flatMap (expand z.1)

def legal (test : Test) : Bool :=
  (decide (∀ i j, test.1 i = test.1 j → i = j)) &&
  test.2.all fun s => decide (s ≠ [] ∧ s.length ≤ 4)

lemma legal_tests : tests.all legal = true := by decide +kernel

/- Exact comparison of two finite sums in the free word module mod 2. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
lemma identity : mask (left ++ right) = 0 := by decide +kernel

end PrimeObstruction.Integral.Four
