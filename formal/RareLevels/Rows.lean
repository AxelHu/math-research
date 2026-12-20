import RareLevels.Bound

/-!
A direct row description. H and G are positive rare heights. The first
height is zero at none and h i at some i. The functions l,r,m give the
three masses having the left, right or both rare heights. The total
first-only contribution is main.
-/

noncomputable section
namespace RareLevels.Two

structure Rows (I : Type*) where
  H : ℝ
  G : ℝ
  main : ℝ
  h : I → ℝ
  l : Option I → ℝ
  r : Option I → ℝ
  m : Option I → ℝ

namespace Rows
open Finset

variable {I : Type*} (R : Rows I)

structure Valid : Prop where
  left : 0 < R.H
  right : 0 < R.G
  axis : 0 ≤ R.main
  height : ∀ i, 0 < R.h i
  L : ∀ i, 0 ≤ R.l i
  R' : ∀ i, 0 ≤ R.r i
  M : ∀ i, 0 ≤ R.m i

def first : Option I → ℝ
  | none => 0
  | some i => R.h i

def s (i : I) := R.h i / R.H
def t (i : I) := R.h i / R.G
def f (i : I) := R.h i * R.l (some i)
def g (i : I) := R.h i * R.r (some i)
def both (i : I) := R.h i * R.m (some i)

def rare (c j : Bool) (i : Option I) :=
  if j then R.H * (R.l i + if c then R.m i else 0)
  else R.G * (R.r i + if c then 0 else R.m i)

def free (c j : Bool) := R.rare c j none

def parameter (p α γ : ℝ) := α*R.H^p / (α*R.H^p + γ*R.G^p)

def rareChoice (x : Bool → Option I → Bool) (z : Option I → Option Bool)
    (j : Bool) (i : Option I) :=
  (if j then R.H else R.G) *
    ((if x j i then (if j then R.l i else R.r i) else 0) +
      (if z i = some j then R.m i else 0))

def firstChoice (x : Bool → Option I → Bool) (z : Option I → Option Bool)
    (i : Option I) :=
  R.first i * ((if x true i then 0 else R.l i) +
    (if x false i then 0 else R.r i) + (if z i = none then R.m i else 0))

variable [Fintype I]

def axis := R.main + ∑ i, (R.f i + R.g i + R.both i)

def safe (q : ℝ) : Prop :=
  ∀ (x : Bool → Option I → Bool) (z : Option I → Option Bool),
    (R.main + ∑ i, R.firstChoice x z i)^q +
      ∑ j, (∑ i, R.rareChoice x z j i)^q ≤ 1

def value (p α γ : ℝ) :=
  R.main + ∑ i, (R.l i * (R.first i ^ p + α*R.H^p)^(1/p) +
    R.r i * (R.first i ^ p + γ*R.G^p)^(1/p) +
    R.m i * (R.first i ^ p + (α*R.H^p + γ*R.G^p))^(1/p))

end Rows

end RareLevels.Two
