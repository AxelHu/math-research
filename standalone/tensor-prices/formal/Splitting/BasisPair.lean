module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Height, the two diagonal exponents, and the exceptional matrix

An entry has a *source* column and a *target* row. The absolute indices
are the height plus the respective diagonal exponent, capped beforehand
at the precision. No assumptions about the characteristic are needed.
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

/-- Integral data in two weighted bases. The identity term of the change
of basis is omitted from `L`. The powers recording the height drops are
also removed. -/
structure System (I R : Type*) [CommRing R] where
  h : I → ℕ
  a : I → ℕ
  b : I → ℕ
  ab : ∀ i, a i ≤ b i
  bound : ∀ i, b i ≤ 5
  L : Matrix I I R
  strict : ∀ i j, L i j ≠ 0 → h i < h j
  inc : ∀ i j, L i j ≠ 0 → h i + a i ≤ h j + b j

namespace System

variable (P : System I R)

def left (i : I) := P.h i + P.a i
def right (i : I) := P.h i + P.b i

def kind (u v : ℕ) (i : I) := P.a i = u ∧ P.b i = v

instance (u v : ℕ) (i : I) : Decidable (P.kind u v i) := by unfold kind; infer_instance

lemma left_right (i : I) : P.left i ≤ P.right i :=
  Nat.add_le_add_left (P.ab i) _

lemma right_le (i : I) : P.right i ≤ P.h i + 5 :=
  Nat.add_le_add_left (P.bound i) _

/-- Extract just the one-step block that needs an integral lift of
its residue intertwining relation. -/
def special : Matrix I I R := Matrix.of fun i j =>
  if P.kind 3 5 i ∧ P.kind 0 2 j ∧ P.h j = P.h i + 1 then P.L i j else 0

def SplitSpecial [Fintype I] : Prop :=
  ∃ W : Matrix I I R, P.special * W * P.special = P.special

lemma special_ne {i j : I} (h : P.special i j ≠ 0) :
    P.kind 3 5 i ∧ P.kind 0 2 j ∧ P.h j = P.h i + 1 ∧ P.special i j = P.L i j := by
  unfold special at *
  rw [Matrix.of_apply] at *
  split at h
  · rename_i hp
    exact ⟨hp.1, hp.2.1, hp.2.2, by simp [hp]⟩
  · contradiction

end System

variable (P : System I R) (Q : System J R)

/-- Select equal-height entries of a specified common type. -/
def diagonalPart (a b : ℕ) (X : Matrix I J k) : Matrix I J k :=
  Matrix.of fun i j => if P.kind a b i ∧ Q.kind a b j ∧ P.h i = Q.h j then X i j else 0

def defect [Fintype I] [Fintype J] (X Y : Matrix I J R) : Matrix I J R :=
  P.L * Y - X * Q.L

/-- No entry goes upward. -/
def Down (X : Matrix I J k) := ∀ i j, X i j ≠ 0 → P.h i ≤ Q.h j

/-- A pair of graded matrices has the same map in the two bases.
Only terms of height drop strictly below `e` are compared. -/
structure Graded [Fintype I] [Fintype J] (π : R →+* k) (e : ℕ)
    (X Y : Matrix I J k) : Prop where
  downX : Down P Q X
  downY : Down P Q Y
  left : ∀ i j, X i j ≠ 0 → P.left i ≤ Q.left j
  right : ∀ i j, Y i j ≠ 0 → P.right i ≤ Q.right j
  compatible : ∀ i j, Q.h j < P.h i + e →
    X i j - Y i j = (P.L.map π * Y - X * Q.L.map π) i j

/-- The ring-theoretic assumptions needed at each height. -/
structure Reduction (R k : Type*) [CommRing R] [CommRing k] where
  π : R →+* k
  p : R
  onto : Function.Surjective π
  ker : ∀ x, π x = 0 ↔ p ∣ x

end Lift

end
end PhasePrices.Splitting
