module

public import CommutingLifts.NestedIdealsOrigin
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic

/-!
# One selection step for a triangular system

J indexes the old ordered positions (λ,w). The word type W and the
function giving available letters accommodate either selection rule.
Only the old diagonal coefficients, preceding zeros and marked-point
conditions are needed here. No dimension or freeness of the new
system is assumed.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

structure Stage (ι R J W : Type*) [CommRing R] where
  a : ℕ
  available : W → Finset ι
  word : J → W
  power : J → (ι →₀ ℕ)
  table : J → W → XYRing ι R
  edges : Finset (ι × ι)
  exponent : J → (ι × ι) → ℕ

namespace Stage

variable {J W : Type*} [Fintype ι]

variable (B : Stage ι R J W)

def orderAt (j : J) (i : ι) := B.a - B.power j i

def Z (j : J) := (B.available (B.word j)).filter fun i => B.power j i = 0

def T (j : J) := (B.available (B.word j)).filter fun i => 0 < B.power j i ∧ B.power j i ≤ B.a

omit [Fintype ι] in
theorem disjoint_Z_T (j : J) : Disjoint (B.Z j) (B.T j) := by
  refine disjoint_left.mpr fun i hi hi' => ?_
  exact (Nat.ne_of_gt (mem_filter.mp hi').2.1) (mem_filter.mp hi).2

def diagonal (j : J) := pivot (B.orderAt j) B.edges (B.exponent j) R

/-- Induction hypotheses on the previous table. -/
structure Triangular [LinearOrder J] : Prop where
  distinct : ∀ p ∈ B.edges, p.1 ≠ p.2
  lead : ∀ j, (B.table j (B.word j)).coeff (B.power j) = B.diagonal j
  earlier : ∀ j k, j < k → (B.table k (B.word j)).coeff (B.power j) = 0
  origin : ∀ k w i, B.table k w ∈ marked i R ^ B.a

/-- The evaluated new column group u^δ H(v) V, where u = xᵢ and v = yᵢ. -/
def entry (p : ℕ × J) (H : Column ι R) (w : W) (i : ι) : XYRing ι R :=
  shifted i p.1 (H.eval (X i)) (B.table p.2 w)

/-- Coefficient used at the appended word wi in the pivot layer. -/
def readAt (p : ℕ × J) (i : ι) (P : XYRing ι R) : YRing ι R :=
  P.coeff (Finsupp.single i p.1 + B.power p.2)

variable [LinearOrder J] (hB : B.Triangular)

include hB in
theorem read_head (p : ℕ × J) (H : Column ι R) (i : ι) :
    B.readAt p i (B.entry p H (B.word p.2) i) = B.diagonal p.2 * H.eval (X i) := by
  rw [entry,readAt,same_shift,hB.lead]

include hB in
theorem read_later {p r : ℕ × J} (hk : p.1 = r.1) (hj : p.2 < r.2)
    (H : Column ι R) (i : ι) :
    B.readAt p i (B.entry r H (B.word p.2) i) = 0 := by
  rw [entry,readAt,hk,same_shift,hB.earlier _ _ hj,zero_mul]

omit [Fintype ι] [LinearOrder J] in
theorem read_zero {p r : ℕ × J} (hk : p.1 < r.1)
    (H : Column ι R) {i : ι} (hi : i ∈ B.Z p.2) :
    B.readAt p i (B.entry r H (B.word p.2) i) = 0 :=
  larger_zero hk _ _ (mem_filter.mp hi).2

include hB in
theorem read_marked {p r : ℕ × J} (hk : p.1 < r.1)
    (H : Column ι R) {i : ι} (hi : i ∈ B.T p.2) :
    X i ^ (B.orderAt p.2 i + 1) ∣ B.readAt p i (B.entry r H (B.word p.2) i) :=
  larger_marked hk _ (hB.origin _ _ _) (mem_filter.mp hi).2.2

end Stage
end
end CommutingLifts.NestedIdeals
