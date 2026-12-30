module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Block extraction at the four cyclic orders

All matrices before reduction are integer lifts. The two copies inside each
summand have opposite signs in the alternating form. Applying the functional
`pick` avoids extending scalars to a quadratic ring.
-/

namespace FourAlgebra

open Matrix

abbrev Site := Fin 4
abbrev Side := Fin 2
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Mat (n : ℕ) := Sq n ℤ
abbrev Bin (n : ℕ) := Sq n (ZMod 2)
abbrev Block (n : ℕ) := Matrix Side Side (Mat n)
abbrev System (n : ℕ) := Matrix Site Site (Block n)

variable {n : ℕ}

/-- The order of each cyclic coordinate at site i is `2 ^ height i`. -/
def height (i : Site) : ℕ := 4 + 2 * i.val

/-- Leading dyadic exponent of an upper block. -/
def depth (i j : Site) : ℕ := 4 + i.val - j.val

theorem depth_lt (i j : Site) (h : i < j) : depth i j < height i := by
  change i.val < j.val at h
  unfold depth height
  omega

/-- Matrix `[[0,-1],[1,-1]]` over the ring of square integer matrices. -/
def rot (n : ℕ) : Block n :=
  Matrix.of fun i j => if j = 0 then (if i = 0 then 0 else 1) else -1

def twice (A : Mat n) : Block n := Matrix.diagonal fun _ => A

def pick (X : Block n) : Mat n := X 1 0 - X 0 1 + X 1 1

theorem pick_zero : pick (0 : Block n) = 0 := by simp [pick]

theorem pick_one : pick (1 : Block n) = 1 := by simp [pick]

theorem pick_add (X Y : Block n) : pick (X + Y) = pick X + pick Y := by
  simp only [pick, Matrix.add_apply]
  abel

theorem pick_sub (X Y : Block n) : pick (X - Y) = pick X - pick Y := by
  simp only [pick, Matrix.sub_apply]
  abel

theorem pick_smul (k : ℤ) (X : Block n) : pick (k • X) = k • pick X := by
  simp only [pick, Matrix.smul_apply, smul_add, smul_sub]

theorem pick_rot (X : Block n) : pick (X * rot n) = pick (rot n * X) := by
  simp [pick, rot, Matrix.mul_apply, Fin.sum_univ_two]
  abel

theorem pick_mul_twice (X : Block n) (A : Mat n) :
    pick (X * twice A) = pick X * A := by
  simp [pick, twice, Matrix.mul_diagonal, Matrix.add_mul, Matrix.sub_mul]

theorem pick_twice_mul (X : Block n) (A : Mat n) :
    pick (twice A * X) = A * pick X := by
  simp [pick, twice, Matrix.diagonal_mul, Matrix.mul_add, Matrix.mul_sub]

/-- The signed block transpose for the two opposite copies, before taking
the adjoint on the internal coordinates. -/
def signedTranspose (X : Block n) : Block n :=
  Matrix.of fun i j => if i = j then (X j i)ᵀ else -(X j i)ᵀ

theorem pick_signedTranspose (X : Block n) :
    pick (signedTranspose X) = (pick X)ᵀ := by
  simp [pick, signedTranspose]
  abel

def binary (A : Mat n) : Bin n := A.map (Int.castRingHom (ZMod 2))

theorem binary_add (X Y : Mat n) : binary (X + Y) = binary X + binary Y := by
  ext i j
  simp [binary]

theorem binary_sub (X Y : Mat n) : binary (X - Y) = binary X - binary Y := by
  ext i j
  simp [binary]

theorem binary_mul (X Y : Mat n) : binary (X * Y) = binary X * binary Y :=
  Matrix.map_mul

theorem binary_one : binary (1 : Mat n) = 1 := by
  ext i j
  simp [binary, Matrix.one_apply]

theorem binary_transpose (X : Mat n) : binary Xᵀ = (binary X)ᵀ := rfl

end FourAlgebra
