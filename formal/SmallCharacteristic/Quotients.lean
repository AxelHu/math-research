import Init

/-!
Kernel-checked matrix certificates for the finite tables of Section 7.
All matrix entries are canonical residues. Every matrix has determinant
one modulo p, so projective equality means equality up to a sign.
The last four entries of each row encode the left generator used to
obtain it, the parent row, and its two left translates.
-/

namespace SmallCharacteristic.Quotients

structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving BEq, Inhabited

structure Row where
  mat : Mat
  slope : Nat
  byY : Bool
  parent : Nat
  leftX : Nat
  leftY : Nat
deriving Inhabited

def identity : Mat := ⟨1, 0, 0, 1⟩

def multiply (p : Nat) (u v : Mat) : Mat :=
  ⟨(u.a * v.a + u.b * v.c) % p, (u.a * v.b + u.b * v.d) % p,
   (u.c * v.a + u.d * v.c) % p, (u.c * v.b + u.d * v.d) % p⟩

def same (p : Nat) (u v : Mat) : Bool :=
  u == v || ((u.a + v.a) % p == 0 && (u.b + v.b) % p == 0 &&
    (u.c + v.c) % p == 0 && (u.d + v.d) % p == 0)

def firstColumn (p : Nat) (m : Mat) (i : Nat) : Bool :=
  if m.c = 0 then i == p else i < p && i * m.c % p == m.a

def rowOK (p : Nat) (x y : Mat) (rows : List Row) (i : Nat) : Bool :=
  let r := rows[i]!
  let u := r.mat
  let parentOK :=
    if i = 0 then u == identity else
    r.parent < i &&
    same p (multiply p (if r.byY then y else x) rows[r.parent]!.mat) u
  u.a < p && u.b < p && u.c < p && u.d < p &&
    u.a * u.d % p == (1 + u.b * u.c) % p &&
    firstColumn p u r.slope && parentOK &&
    r.leftX < rows.length && same p (multiply p x u) rows[r.leftX]!.mat &&
    r.leftY < rows.length && same p (multiply p y u) rows[r.leftY]!.mat

def smallOrder (p : Nat) (m : Mat) : Nat :=
  if same p m identity then 1 else
  let m₂ := multiply p m m
  if same p m₂ identity then 2 else
  let m₃ := multiply p m m₂
  if same p m₃ identity then 3 else
  let m₄ := multiply p m m₃
  if same p m₄ identity then 4 else
  if same p (multiply p m m₄) identity then 5 else 0

/-- Check generation, closure, regularity and the order distribution. -/
def certify (p b c : Nat) (counts : List Nat) (table : List Row) : Bool :=
  let x : Mat := ⟨0, 1, p - 1, 0⟩
  let y : Mat := ⟨2, b, c, p - 1⟩
  let rows := List.range (p + 1)
  let orders := table.map (fun r => smallOrder p r.mat)
  let slopes := table.map Row.slope
  table.length == p + 1 &&
    rows.all (rowOK p x y table) &&
    rows.all (fun j => slopes.contains j) &&
    orders.all (fun k => 1 ≤ k && k ≤ 5) &&
    [1,2,3,4,5].map (fun j => orders.count j) == counts

def rows11 : List Row := [
  ⟨⟨1, 0, 0, 1⟩, 11, false, 0, 1, 2⟩,
  ⟨⟨0, 1, 10, 0⟩, 0, false, 0, 0, 3⟩,
  ⟨⟨2, 5, 6, 10⟩, 4, true, 0, 4, 5⟩,
  ⟨⟨6, 2, 1, 6⟩, 6, true, 1, 6, 7⟩,
  ⟨⟨6, 10, 9, 6⟩, 8, false, 2, 2, 8⟩,
  ⟨⟨1, 5, 6, 9⟩, 2, true, 2, 9, 0⟩,
  ⟨⟨1, 6, 5, 9⟩, 9, false, 3, 3, 9⟩,
  ⟨⟨6, 1, 2, 6⟩, 3, true, 3, 8, 1⟩,
  ⟨⟨2, 6, 5, 10⟩, 7, true, 4, 7, 10⟩,
  ⟨⟨6, 9, 10, 6⟩, 5, false, 5, 5, 11⟩,
  ⟨⟨7, 7, 7, 4⟩, 1, true, 8, 11, 4⟩,
  ⟨⟨7, 4, 4, 4⟩, 10, true, 9, 10, 6⟩]

def rows23 : List Row := [
  ⟨⟨1, 0, 0, 1⟩, 23, false, 0, 1, 2⟩,
  ⟨⟨0, 1, 22, 0⟩, 0, false, 0, 0, 3⟩,
  ⟨⟨2, 6, 11, 22⟩, 19, true, 0, 4, 5⟩,
  ⟨⟨17, 2, 1, 11⟩, 17, true, 1, 6, 7⟩,
  ⟨⟨11, 22, 21, 17⟩, 6, false, 2, 2, 8⟩,
  ⟨⟨1, 6, 11, 21⟩, 21, true, 2, 9, 0⟩,
  ⟨⟨1, 11, 6, 21⟩, 4, false, 3, 3, 10⟩,
  ⟨⟨17, 1, 2, 11⟩, 20, true, 3, 11, 1⟩,
  ⟨⟨10, 8, 8, 18⟩, 7, true, 4, 12, 13⟩,
  ⟨⟨11, 21, 22, 17⟩, 12, false, 5, 5, 14⟩,
  ⟨⟨15, 10, 5, 8⟩, 3, true, 6, 15, 16⟩,
  ⟨⟨2, 11, 6, 22⟩, 8, false, 7, 7, 17⟩,
  ⟨⟨8, 18, 13, 15⟩, 13, false, 8, 8, 11⟩,
  ⟨⟨22, 9, 10, 1⟩, 16, true, 8, 18, 4⟩,
  ⟨⟨16, 6, 7, 7⟩, 22, true, 9, 19, 15⟩,
  ⟨⟨5, 8, 8, 13⟩, 15, false, 10, 10, 9⟩,
  ⟨⟨14, 22, 22, 10⟩, 9, true, 10, 20, 6⟩,
  ⟨⟨17, 16, 16, 7⟩, 14, true, 11, 21, 12⟩,
  ⟨⟨10, 1, 1, 14⟩, 10, false, 13, 13, 22⟩,
  ⟨⟨7, 7, 7, 17⟩, 1, false, 14, 14, 18⟩,
  ⟨⟨22, 10, 9, 1⟩, 5, false, 16, 16, 23⟩,
  ⟨⟨16, 7, 6, 7⟩, 18, false, 17, 17, 20⟩,
  ⟨⟨3, 17, 17, 20⟩, 11, true, 18, 23, 19⟩,
  ⟨⟨6, 3, 3, 17⟩, 2, true, 20, 22, 21⟩]

def rows59 : List Row := [
  ⟨⟨1, 0, 0, 1⟩, 59, false, 0, 1, 2⟩,
  ⟨⟨0, 1, 58, 0⟩, 0, false, 0, 0, 3⟩,
  ⟨⟨2, 2, 28, 58⟩, 38, true, 0, 4, 5⟩,
  ⟨⟨57, 2, 1, 28⟩, 57, true, 1, 6, 7⟩,
  ⟨⟨28, 58, 57, 57⟩, 45, false, 2, 2, 8⟩,
  ⟨⟨1, 2, 28, 57⟩, 19, true, 2, 9, 0⟩,
  ⟨⟨1, 28, 2, 57⟩, 30, false, 3, 3, 10⟩,
  ⟨⟨57, 1, 2, 28⟩, 58, true, 3, 11, 1⟩,
  ⟨⟨52, 53, 19, 33⟩, 40, true, 4, 12, 13⟩,
  ⟨⟨28, 57, 58, 57⟩, 31, false, 5, 5, 14⟩,
  ⟨⟨6, 52, 26, 19⟩, 32, true, 6, 15, 16⟩,
  ⟨⟨2, 28, 2, 58⟩, 1, false, 7, 7, 17⟩,
  ⟨⟨19, 33, 7, 6⟩, 28, false, 8, 8, 18⟩,
  ⟨⟨24, 54, 21, 35⟩, 18, true, 8, 19, 4⟩,
  ⟨⟨54, 51, 18, 5⟩, 3, true, 9, 20, 21⟩,
  ⟨⟨26, 19, 53, 7⟩, 35, false, 10, 10, 22⟩,
  ⟨⟨5, 24, 24, 21⟩, 42, true, 10, 23, 6⟩,
  ⟨⟨8, 54, 54, 18⟩, 22, true, 11, 24, 25⟩,
  ⟨⟨52, 19, 53, 33⟩, 11, true, 12, 25, 26⟩,
  ⟨⟨21, 35, 35, 5⟩, 36, false, 13, 13, 27⟩,
  ⟨⟨18, 5, 5, 8⟩, 39, false, 14, 14, 28⟩,
  ⟨⟨26, 53, 19, 7⟩, 20, true, 14, 22, 9⟩,
  ⟨⟨40, 52, 26, 53⟩, 56, true, 15, 21, 29⟩,
  ⟨⟨24, 21, 54, 35⟩, 7, false, 16, 16, 30⟩,
  ⟨⟨54, 18, 51, 5⟩, 8, false, 17, 17, 31⟩,
  ⟨⟨6, 26, 52, 19⟩, 16, true, 17, 18, 11⟩,
  ⟨⟨33, 45, 46, 27⟩, 2, true, 18, 32, 12⟩,
  ⟨⟨53, 21, 22, 31⟩, 48, true, 19, 33, 34⟩,
  ⟨⟨46, 26, 27, 14⟩, 17, true, 20, 34, 35⟩,
  ⟨⟨14, 33, 32, 46⟩, 41, true, 22, 36, 15⟩,
  ⟨⟨38, 53, 28, 22⟩, 14, true, 23, 37, 38⟩,
  ⟨⟨33, 46, 45, 27⟩, 44, true, 24, 38, 39⟩,
  ⟨⟨46, 27, 26, 14⟩, 29, false, 26, 26, 40⟩,
  ⟨⟨22, 31, 6, 38⟩, 43, false, 27, 27, 41⟩,
  ⟨⟨32, 45, 46, 26⟩, 52, true, 27, 28, 19⟩,
  ⟨⟨28, 21, 22, 6⟩, 12, true, 28, 42, 20⟩,
  ⟨⟨32, 46, 45, 26⟩, 23, false, 29, 29, 43⟩,
  ⟨⟨28, 22, 21, 6⟩, 21, false, 30, 30, 44⟩,
  ⟨⟨14, 32, 33, 46⟩, 4, true, 30, 31, 23⟩,
  ⟨⟨38, 28, 53, 22⟩, 33, true, 31, 45, 24⟩,
  ⟨⟨26, 23, 23, 34⟩, 55, true, 32, 46, 47⟩,
  ⟨⟨56, 20, 20, 4⟩, 50, true, 33, 47, 48⟩,
  ⟨⟨22, 6, 31, 38⟩, 54, false, 35, 35, 49⟩,
  ⟨⟨36, 26, 25, 23⟩, 51, true, 36, 50, 51⟩,
  ⟨⟨39, 56, 55, 20⟩, 5, true, 37, 51, 52⟩,
  ⟨⟨53, 22, 21, 31⟩, 25, false, 39, 39, 53⟩,
  ⟨⟨23, 34, 33, 36⟩, 15, false, 40, 40, 45⟩,
  ⟨⟨39, 55, 56, 20⟩, 46, true, 40, 41, 32⟩,
  ⟨⟨34, 48, 14, 25⟩, 53, true, 41, 54, 33⟩,
  ⟨⟨47, 29, 54, 12⟩, 26, true, 42, 55, 50⟩,
  ⟨⟨25, 23, 23, 33⟩, 37, false, 43, 43, 42⟩,
  ⟨⟨4, 39, 39, 56⟩, 47, true, 43, 44, 36⟩,
  ⟨⟨11, 34, 34, 14⟩, 9, true, 44, 56, 37⟩,
  ⟨⟨30, 47, 47, 54⟩, 27, true, 45, 57, 46⟩,
  ⟨⟨14, 25, 25, 11⟩, 10, false, 48, 48, 58⟩,
  ⟨⟨54, 12, 12, 30⟩, 34, false, 49, 49, 54⟩,
  ⟨⟨34, 14, 48, 25⟩, 13, false, 52, 52, 59⟩,
  ⟨⟨47, 54, 29, 12⟩, 24, false, 53, 53, 56⟩,
  ⟨⟨19, 13, 13, 40⟩, 6, true, 54, 59, 55⟩,
  ⟨⟨46, 19, 19, 13⟩, 49, true, 56, 58, 57⟩]


set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

theorem table11 : certify 11 5 6 [1, 3, 8, 0, 0] rows11 = true := by
  decide +kernel

theorem table23 : certify 23 6 11 [1, 9, 8, 6, 0] rows23 = true := by
  decide +kernel

theorem table59 : certify 59 2 28 [1, 15, 20, 0, 24] rows59 = true := by
  decide +kernel

/-- Incidence count for orders 2, 3, 4 and 5. Among stabilizers of
orders at most five, the only proper divisibility to account for is
2 dividing 4. Each nonidentity element fixes two points. -/
def Census (d a₂ a₃ a₄ a₅ k₂ k₃ k₄ k₅ : Nat) : Prop :=
  4 * a₂ = d * k₂ + 2 * a₄ ∧ 3 * a₃ = d * k₃ ∧
    4 * a₄ = d * k₄ ∧ 5 * a₅ = 2 * d * k₅

theorem orbits11 {u v w z : Nat} (h : Census 12 3 8 0 0 u v w z) :
    u = 1 ∧ v = 2 ∧ w = 0 ∧ z = 0 := by
  unfold Census at h
  omega

theorem orbits23 {u v w z : Nat} (h : Census 24 9 8 6 0 u v w z) :
    u = 1 ∧ v = 1 ∧ w = 1 ∧ z = 0 := by
  unfold Census at h
  omega

theorem orbits59 {u v w z : Nat} (h : Census 60 15 20 0 24 u v w z) :
    u = 1 ∧ v = 1 ∧ w = 0 ∧ z = 1 := by
  unfold Census at h
  omega

end SmallCharacteristic.Quotients
