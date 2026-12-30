module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Opposite filtrations from generation and two symmetries
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Module

variable {K : Type*} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

namespace Opposite

/-- The images are allowed to come from an infinite family. The increasing and
decreasing steps are indexed by the same cut, so that the upper step in a
grading comparison uses indices strictly greater than the cut. -/
theorem cover {ι : Type*} (t : ι → V →ₗ[K] W)
    (generate : (⨆ i, LinearMap.range (t i)) = ⊤)
    (A B : ℤ → Submodule K V) (P F : ℤ → Submodule K W)
    (splits : ∀ k, A k ⊔ B k = ⊤)
    (degree : ι → ℤ)
    (up : ∀ i k, (A k).map (t i) ≤ P (k + degree i))
    (down : ∀ i k, (B k).map (t i) ≤ F (k + degree i)) (k : ℤ) :
    P k ⊔ F k = ⊤ := by
  apply top_unique
  rw [← generate]
  refine iSup_le fun i => ?_
  rw [← Submodule.map_top, ← splits (k - degree i), Submodule.map_sup]
  exact sup_le_sup (by simpa using up i (k - degree i))
    (by simpa using down i (k - degree i))

variable [FiniteDimensional K W]

/-- Symmetry of the two marginal distributions suffices. We need no
symmetry inside a fixed cohomological degree. -/
theorem complementary (P F : ℤ → Submodule K W) (g : ℤ)
    (total : ∀ i, P i ⊔ F i = ⊤)
    (symmP : ∀ i, finrank K (P i) + finrank K (P (2*g-i-1)) = finrank K W)
    (symmF : ∀ i, finrank K (F i) + finrank K (F (2*g-i-1)) = finrank K W)
    (k : ℤ) : IsCompl (P k) (F k) := by
  have h (i : ℤ) :
      finrank K W + finrank K ↥(P i ⊓ F i) =
        finrank K (P i) + finrank K (F i) := by
    have hi := (P i).finrank_sup_add_finrank_inf_eq (F i)
    rw [total i, finrank_top] at hi
    exact hi
  refine ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp ?_), codisjoint_iff.mpr (total k)⟩
  have h₁ := h k
  have h₂ := h (2*g-k-1)
  have h₃ := symmP k
  have h₄ := symmF k
  omega

end Opposite

end Shift

end
end CommutingLifts
