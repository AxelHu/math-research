import ConditionalPowers.OriginalReturnSimultaneous

/-! An explicit choice of Euclidean coordinate charts. None of the
arguments on invariant quotients asks for a new norm on the input. -/

noncomputable section
open Set
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

abbrev Coord (i : S.I) := Fin (Module.finrank ℝ (Space (S.arm i)))

def coordinates (i : S.I) : Space (S.arm i) ≃L[ℝ] (S.Coord i → ℝ) :=
  (Module.finBasis ℝ (Space (S.arm i))).equivFun.toContinuousLinearEquiv

def euclidean (i : S.I) : EuclideanSpace ℝ (S.Coord i) ≃L[ℝ] (S.Coord i → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : S.Coord i => ℝ)

def axes : S.Axes where
  Y i := EuclideanSpace ℝ (S.Coord i)
  J i := S.Coord i
  e i := (S.coordinates i).trans (S.euclidean i).symm
  u := S.euclidean

end ConditionalPowers.OriginalReturnProducts.Sources
