/-! A closed integer test for open intervals of signed slopes.
A positive denominator is part of the check at both ends.
The two sides of the label test are strict because slopes are interior. -/

namespace QuarterSlices

structure Point where
  num : Int
  den : Int

def Point.valid (a : Point) : Bool :=
  decide (0 < a.den ∧ -a.den ≤ a.num ∧ a.num ≤ a.den)

def Point.mass (a : Point) (x y : Int) : Int :=
  (x*a.den - y*a.num).natAbs + ((y*a.den + x*a.num).natAbs : Int)

def scale : Int := 1220703125

def Point.pad (a : Point) : Int :=
  937500 * a.mass 117 44 + 60 * a.mass 11753 10296 + 15625 * a.den

def forward (a b : Point) (q : Int) : Bool :=
  decide ((q*a.num / a.den + 1) * scale * b.den <
          q*b.num*scale + b.pad)

def possible (a b : Point) (q : Int) : Bool :=
  if q = 0 then true else
  if 0 < q then forward a b q else forward b a q

def tally (a b : Point) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally a b j n + if possible a b ((n:Int)-j) then 1 else 0

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

def rowCheck (a b : Point) (m : Nat) : Bool :=
  every (fun j => decide (tally a b j 13 ≤ m)) 13

structure Price where
  p : Nat
  q : Nat
  units : Nat

def price : Nat → Price
  | 1 => ⟨0, 1, 0⟩
  | 2 => ⟨263, 1832, 143558952⟩
  | 3 => ⟨433, 1903, 227535471⟩
  | 4 => ⟨263, 916, 287117904⟩
  | 5 => ⟨1, 3, 333333334⟩
  | 6 => ⟨1461, 3937, 371094743⟩
  | 7 => ⟨507, 1258, 403020668⟩
  | 8 => ⟨1432, 3325, 430676692⟩
  | 9 => ⟨866, 1903, 455070941⟩
  | 10 => ⟨1909, 4003, 476892331⟩
  | 11 => ⟨1917, 3860, 496632125⟩
  | 12 => ⟨1721, 3344, 514653111⟩
  | 13 => ⟨876, 1649, 531231050⟩
  | _ => ⟨0, 0, 0⟩

def priceCheck (m : Nat) : Bool :=
  let c := price m
  decide (0 < m ∧ m ≤ 13 ∧ 0 < c.q ∧ m^c.q ≤ 125^c.p ∧
          1000000000 * c.p ≤ c.units * c.q)

def cross (a b : Point) : Int := b.num*a.den - a.num*b.den

def inner (a b : Point) : Int := b.den*a.den + a.num*b.num

def angleCheck (a b : Point) (u v : Int) : Bool :=
  let x := cross a b
  let y := inner a b
  decide (0 < x ∧ 0 < y ∧ 0 < u ∧ u ≤ v ∧
    3*u*y^3 ≤ 10000000000 * (3*x*y^2 - x^3) ∧
    10000000000 * (15*x*y^4 - 5*x^3*y^2 + 3*x^5) ≤ 15*v*y^5)

inductive Table
  | leaf (m : Nat) (low high : Int)
  | fork (c : Point) (left right : Table)

def Table.ok : Table → Point → Point → Bool
  | .leaf m u v, a, b =>
      a.valid && b.valid && angleCheck a b u v && priceCheck m && rowCheck a b m
  | .fork c l r, a, b => l.ok a c && r.ok c b

def Table.low : Table → Int
  | .leaf _ u _ => u
  | .fork _ l r => l.low + r.low

def Table.high : Table → Int
  | .leaf m _ v => v * (price m).units
  | .fork _ l r => l.high + r.high

def Table.size : Table → Nat
  | .leaf _ _ _ => 1
  | .fork _ l r => l.size + r.size

def left : Point := ⟨-1, 1⟩
def right : Point := ⟨1, 1⟩

end QuarterSlices
