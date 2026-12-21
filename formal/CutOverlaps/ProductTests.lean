import CutOverlaps.TestCoordinates

/-! A local evaluation inequality and tests for a single
proposed spelling. These quantities are on the unrestricted
reference law. There are no endpoint sets, tree budgets or
conditional entropy statements in this interface. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components Grid

def width (A : Type*) [Fintype A] := 1 + symbolBits (Fintype.card A)

def rare (A : Type*) [Fintype A] := 4 + 2*symbolBits (Fintype.card A)

def cap (a N : ℕ) := magnitude ((a+2)*N)

def within (a N : ℕ) (t : ℝ) := a = 0 ∨ t ≤ cap a N

variable {A X : Type*} [MeasurableSpace A] [MetricSpace X] [CompactSpace X]
    [Fintype A] {f : A → Action X}

def relevant (f : A → Action X) (b a N : ℕ) (u v : Path A) :=
  a = 0 ∨ tolerance (cap a N) ≤ dist (multiply f b u) (multiply f b v)

structure ProductTests (f : A → Action X) (Q : Measure (Path A)) (P O : Cells (Path A))
    (U : Set (Path A)) (b N a D M : ℕ) (β : ℝ) where
  center : X
  factor : ℝ≥0
  lower : 1 ≤ (factor:ℝ)
  upper : (factor:ℝ) ≤ 2^(D*N)
  localized : ∀ u ∈ U, ∀ v ∈ U, ∀ t : ℝ, 0 ≤ t → within a N t →
    tolerance t ≤ dist (multiply f b u) (multiply f b v) →
    tolerance (((D*N:ℕ):ℝ)*(1+t)) ≤ dist ((multiply f b u).map center) ((multiply f b v).map center)
  test : ∀ k : ℕ, D*N ≤ k → 2*k+D*N ≤ M → ∀ u ∈ U,
    ∃ E, ∃ mE : MeasurableSet E, O.refines (Cells.flag E mE) ∧
      (∀ v ∈ U, block 0 b v = block 0 b u →
        β * Q.real (P.atPoint v) ≤ Q.real (E ∩ P.atPoint v)) ∧
      (∀ v ∈ U, relevant f b a N u v →
        tolerance ((k:ℝ)+width A*N) ≤ gap f b center factor u v →
        gap f b center factor u v ≤ tolerance k →
        Q.real (E ∩ P.atPoint v) ≤ tolerance (rare A*N) * Q.real (P.atPoint v))

structure Window (A : Type*) [Fintype A] (a N D M h : ℕ) (t : ℝ) : Prop where
  pos : 1 ≤ N
  lo : D*N ≤ h
  endLevel : 2*h+D*N ≤ M
  nn : 0 ≤ t
  allowed : within a N t
  far : ((D*N:ℕ):ℝ)*(1+t) < h
  band : within a N ((h:ℝ) + width A*N + ((D*N:ℕ):ℝ))

end CutOverlaps.Geometric
