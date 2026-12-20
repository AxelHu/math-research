import EvenCotangentTop.SevenData

/-! Section 4, the five interpolation equations in factored form.

The lines are y = i*x + i^2 over F₇. Abscissa differences along i
are x_ij - x_ik = k - j and the value of the equation of line i
at p_rs is -(r-i)(s-i). All arithmetic here uses natural representatives.
A row is a sum of seven initial values, each given its final coefficient
modulo 7 before packing. No packed column exceeds 7 * 6 * 6.
-/

namespace EvenCotangentTop.Seven

def sub7 (x y : Nat) : Nat := (x + 7 - y) % 7

/-- Slope labels after the transposition and the cyclic translation. -/
def label (row i : Nat) : Nat :=
  let (a,b,shift) :=
    if row < 35 then (0, if row < 7 then 0 else row / 7 + 2, row % 7)
    else if row < 38 then (1,3,row-35)
    else if row < 45 then (1,4,row-38)
    else (1,5,row-45)
  let swapped := if i = a then b else if i = b then a else i
  (swapped + shift) % 7

def labelsDistinct (r : Nat) : Bool :=
  every (fun i => every (fun k => (label r k != label r i)) i) 7

theorem distinct_test : every labelsDistinct 48 = true := by decide +kernel

theorem distinct {r i k : Nat} (hr : r < 48) (hi : i < 7) (hk : k < i) :
    label r k ≠ label r i := by
  have h := (every_iff _ _).mp distinct_test r hr
  unfold labelsDistinct at h
  exact bne_iff_ne.mp ((every_iff _ _).mp ((every_iff _ _).mp h i hi) k hk)

/-- Zero-based lexicographic edge index. -/
def pairIndex (i k : Nat) : Nat :=
  let a := min i k
  let b := max i k
  a * (13-a) / 2 + (b-a-1)

/-- One line's Vandermonde, crossing, and residual-node factors in (9).
The three chosen nodes have other labels a,b,c. -/
def lineScale (i k a b c r s : Nat) : Nat :=
  let vand := sub7 a b * sub7 b c * sub7 c a
  let root := sub7 k a * sub7 k b * sub7 k c
  (vand * sub7 r i * sub7 s i)^2 * root % 7

/-- The two saturated lines, their two triples of neighbors, and
the single remaining node (r,s) specify an initial linear form. -/
def initial (factor i k a b c u v w r s : Nat) : Nat :=
  let scale := factor * lineScale i k a b c r s * lineScale k i u v w r s % 7
  let x := (14-r-s) % 7
  let y := (49-r*s) % 7
  scale * (x + radix * y + radix^2) * radix^(3 * pairIndex i k)

/-- In equations 1 through 4 the fixed neighbors are 4 and d.
The three candidates are h,2,3. The extra argument x denotes the
candidate whose coefficient is being read. -/
def denom (π : Nat → Nat) (d h x : Nat) : Nat :=
  let fixed := (sub7 (π 4) (π x) * sub7 (π d) (π x))^2
  let other := if x = h then 2 else h
  let last := if x = 3 then 2 else 3
  fixed * sub7 (π other) (π x) * sub7 (π last) (π x) % 7

/-- Coefficient after solving at candidate 2. Fifth power gives
the inverse of a nonzero residue modulo 7. -/
def solveAtTwo (π : Nat → Nat) (d h x : Nat) : Nat :=
  (7 - denom π d h 2) * (denom π d h x)^5 % 7

/-- In the final equation the fixed neighbor is 4 and the candidates
are 0,1,2,5,6. At 5 and 6 a line carries four inputs, forcing zero. -/
def finalWeight (π : Nat → Nat) (x : Nat) : Nat :=
  let diff := fun j => if x = j then 1 else sub7 (π j) (π x)
  (diff 4 ^ 2 * diff 0 * diff 1 * diff 2 * diff 5 * diff 6)^5 % 7

/-- Use h=1 for the first two equations and h=0 for the next two.
First solve on line 6, then substitute this value on line 5. -/
def chain (π : Nat → Nat) (h : Nat) : Nat :=
  let c := finalWeight π h
  let d := c * solveAtTwo π 6 h h % 7
  let first := initial (d * solveAtTwo π 5 h h) (π h) (π 4)
     (π 3) (π 5) (π 6) (π 3) (π 5) (π 6) (π 5) (π 6)
  let second := initial (d * solveAtTwo π 5 h 3) (π 3) (π 5)
     (π h) (π 4) (π 6) (π h) (π 4) (π 6) (π 4) (π 6)
  let third := initial (c * solveAtTwo π 6 h 3) (π 3) (π 6)
     (π h) (π 4) (π 5) (π 2) (π 4) (π 5) (π 4) (π 5)
  first + second + third

/-- All 63 columns before selecting the minor. -/
def raw (row : Nat) : Nat :=
  let π := label row
  chain π 1 + chain π 0 +
    initial (finalWeight π 2) (π 2) (π 4)
      (π 3) (π 5) (π 6) (π 3) (π 5) (π 6) (π 5) (π 6)

def column (j : Nat) : Nat := if j < 46 then j else if j = 46 then 48 else 51

def rowTest (i : Nat) : Bool :=
  every (fun j => digit (minorRows i) j == digit (raw i) (column j) % 7) 48

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem rows_test : every rowTest 48 = true := by decide +kernel

theorem row_entry {i j : Nat} (hi : i < 48) (hj : j < 48) :
    digit (minorRows i) j = digit (raw i) (column j) % 7 := by
  have h := (every_iff _ _).mp rows_test i hi
  unfold rowTest at h
  exact eq_of_beq ((every_iff _ _).mp h j hj)

end EvenCotangentTop.Seven
