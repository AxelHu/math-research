import CutOverlaps.PlaceSelectActionAffine
import CutOverlaps.PlaceSelectActionSystem

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

variable [Fintype A] [Nonempty A] {D : ℝ}

/-- On a Möbius domain either a single analytic coordinate makes
all letters affine, or the actual distinct levels supply arbitrarily
heavy free families, preserving a nonreal multiplier in dimension two. -/
theorem System.alternative (sys : System Ω f)
    (cut : ∀ T : Set ℂ, T.Finite → Places.Narrow (↑(Subring.closure T) : Set ℂ))
    (c : Core F K) (cases : D = 1 ∨ D = 2 ∧ ¬ AllReal Ω f) :
    AffineCoordinate Ω f ∨ Selects F K D := by
  obtain ⟨G,q⟩ := sys.matching F
  by_cases h : Irreducible G
  · exact Or.inr (q.selects h (arithmetic G cut) c cases)
  exact Or.inl (q.affine h)

/-- If a nonreal multiplier is present, the selection in the
non-affine case retains a polynomial fraction at every large length. -/
theorem System.retains (sys : System Ω f)
    (cut : ∀ T : Set ℂ, T.Finite → Places.Narrow (↑(Subring.closure T) : Set ℂ))
    (c : Core F K) (na : ¬ AffineCoordinate Ω f) (nr : ¬ AllReal Ω f)
    {s : ℝ} (hs : 0 ≤ s) : Sets.Retains F K 2 s := by
  obtain ⟨G,q⟩ := sys.matching F
  exact q.retains (Classical.byContradiction fun h => na (q.affine h)) (arithmetic G cut) nr c hs

end Projective

end CutOverlaps.PlaceSelect
