import TraceCompletion
import Mathlib.RingTheory.Trace.Basic

namespace TraceCompletion.CoordinateStatement

open CoordinateWidth

/-- With the manuscript's prescribed first coordinate, the
quadratic-extension upper bound uses the nonsquare condition on −κ. -/
theorem correctedUpper {M : Type*} [Field M]
    (κ : M) (ns : ∀ t : M, t^2≠-κ) (h2 : (2:M)≠0)
    (u v x y : M×M) (hs : u+v=x+y)
    (hq : squareCoordinates κ u+squareCoordinates κ v =
      squareCoordinates κ x+squareCoordinates κ y) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) :=
  quadraticGraphSidon κ ns h2 u v x y hs hq

/-- If κ=−1, every nonzero y produces the two nonzero witness
vectors (y,y), (−y,y). In a trace-zero subspace all four points
of this pair-sum collision lie in the prescribed domain. -/
theorem minusOneCollision {M : Type*} [Field M] (y : M) (hy : y≠0) :
    let a : M×M := (y,y)
    let b : M×M := (-y,y)
    squareCoordinates (-1) 0 + squareCoordinates (-1) (a+b) =
      squareCoordinates (-1) a + squareCoordinates (-1) b ∧
    ¬ ((0:M×M)=a ∧ a+b=b) ∧ ¬ ((0:M×M)=b ∧ a+b=a) := by
  simpa only [one_mul] using (signCollision (-1) 1 y (by simp) hy).2

/-- With H the actual trace kernel and degree at least three, the
upper construction on H × H has the exact nonsquare criterion. -/
theorem traceZeroSidon_iff {F M : Type*} [Field F] [Field M] [Algebra F M]
    (κ : M) (dim : 2 < Module.finrank F M) (two : (2 : M) ≠ 0) :
    let H := (Algebra.trace F M).ker
    (∀ u v x y : M × M, u ∈ H.prod H → v ∈ H.prod H →
      x ∈ H.prod H → y ∈ H.prod H → u + v = x + y →
      squareCoordinates κ u + squareCoordinates κ v =
        squareCoordinates κ x + squareCoordinates κ y →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ∀ t : M, t ^ 2 ≠ -κ :=
  hyperplaneSidon_iff (Algebra.trace F M) κ dim two

#print axioms traceZeroSidon_iff

end TraceCompletion.CoordinateStatement
