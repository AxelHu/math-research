module
public import CommutingLifts.CollisionsCount
public import CommutingLifts.CollisionsChange

/-!
# Action on embedded images and on filtered scalar frames
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Matrix
open scoped Classical

variable {R I J U W Z : Type*} [CommRing R] [Fintype U] {P : Matrix W U R}
    {A : Submodule R (U → R)} {B : Submodule R (W → R)}

/-- A fixed ambient operation taking the first subspace into the second. -/
def Carries (P : Matrix W U R) (A : Submodule R (U → R)) (B : Submodule R (W → R)) :=
  ∀ ⦃v⦄, v ∈ A → P *ᵥ v ∈ B

namespace Carries

theorem id [DecidableEq U] (A : Submodule R (U → R)) : Carries 1 A A := by
  intro v hv
  rwa [Matrix.one_mulVec]

theorem comp [Fintype W] {Q : Matrix Z W R} {C : Submodule R (Z → R)}
    (h : Carries Q B C) (k : Carries P A B) : Carries (Q * P) A C := by
  intro v hv
  rw [← Matrix.mulVec_mulVec]
  exact h (k hv)

theorem add {Q : Matrix W U R}
    (h : Carries Q A B) (k : Carries P A B) : Carries (Q + P) A B := by
  intro v hv
  rw [Matrix.add_mulVec]
  exact B.add_mem (h hv) (k hv)

theorem scale (h : Carries P A B) (c : R) : Carries (c • P) A B := by
  intro v hv
  rw [Matrix.smul_mulVec]
  exact B.smul_mem _ (h hv)

theorem of_factor [Fintype I] [Fintype J] {X : Matrix U I R} {Y : Matrix W J R}
    {M : Matrix J I R} (h : Y * M = P * X) : Carries P X.mulVecLin.range Y.mulVecLin.range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨M *ᵥ v,(Matrix.mulVec_mulVec v Y M).trans
    ((congrArg (fun Z => Z *ᵥ v) h).trans (Matrix.mulVec_mulVec v P X).symm)⟩

theorem factor [Fintype I] [Fintype J] {X : Matrix U I R} {Y : Matrix W J R}
    (h : Carries P X.mulVecLin.range Y.mulVecLin.range) :
    ∃ M, Y * M = P * X := by
  refine Bridge.factor_matrix _ _ ?_
  intro i
  exact h (Bridge.each_column X i)

theorem from_low [Fintype I] (M : Matrix U I R) (d : I → ℕ) (n : ℕ) :
    Carries P (Filtered.low M d n) B ↔ ∀ i, d i ≤ n → P *ᵥ M.col i ∈ B :=
  Filtered.low_le M d n (B.comap P.mulVecLin)

end Carries

end Collisions

end
end CommutingLifts
