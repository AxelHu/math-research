module
public import CommutingLifts.MatroidTestsSchurBinary
public import CommutingLifts.MatroidTestsReject
public import CommutingLifts.MatroidTestsStatement

/-!
# Universal symmetry and Schur positivity are equivalent to graphic closure of all flats
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Grid Alternant

namespace OnPairs

variable {s d : ℕ} (A : OnPairs s d)

def IsQuotient : Prop := ∀ B, A.M.IsFlat B → ∃ p, edges p = B

def SymmetricOnAll : Prop :=
  ∀ ⦃V C T : Type⦄ [Fintype V] [Fintype C] [Fintype T]
    [LinearOrder V] [LinearOrder C] [LinearOrder T]
    ⦃g : Grid V C T⦄ (D : g.Setting s) (n : ℕ), Symmetric (A.psi D n)

def PositiveOnAll : Prop :=
  ∀ ⦃V C T : Type⦄ [Fintype V] [Fintype C] [Fintype T]
    [LinearOrder V] [LinearOrder C] [LinearOrder T]
    ⦃g : Grid V C T⦄ (D : g.Setting s) (n : ℕ), Positive (Fintype.card V) (A.psi D n)

theorem symmetric_of_positive (h : A.PositiveOnAll) : A.SymmetricOnAll := by
  intro V C T _ _ _ _ _ _ g D n
  exact (h D n).symmetric

theorem positive_of_quotient (h : A.IsQuotient) : A.PositiveOnAll := by
  intro V C T _ _ _ _ _ _ g D n
  exact (Graphic.positivity D ⟨A,h⟩ n).2.2

def Passes (o : OrderCode s) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (R : Rooks s V), Function.Surjective R.tag →
    Fintype.card V ≤ s+1+2*(d-1) →
    binary 2 1 (A.psi (R.setting o) 2) = binary 1 2 (A.psi (R.setting o) 2)

theorem passes_of_symmetric (o : OrderCode s) (h : A.SymmetricOnAll) :
    A.Passes o := by
  intro V _ R _ _
  exact binary_symm (h (R.setting o) 2) 2 1

theorem quotient_of_passes (o : OrderCode s) (h : A.Passes o) : A.IsQuotient := by
  apply A.clique_of_equal o
  intro V _ R hr hc
  rw [← R.actual o A, ← R.actual o A]
  exact h R hr hc

theorem finite_test (o : OrderCode s) : A.Passes o ↔ A.IsQuotient :=
  ⟨A.quotient_of_passes o, fun h =>
    A.passes_of_symmetric o (A.symmetric_of_positive (A.positive_of_quotient h))⟩

theorem universal_symmetry : A.SymmetricOnAll ↔ A.IsQuotient := by
  let o : OrderCode s := Fintype.equivFinOfCardEq (by simp [Clr])
  exact ⟨fun h => (A.finite_test o).mp (A.passes_of_symmetric o h),
    fun h => A.symmetric_of_positive (A.positive_of_quotient h)⟩

theorem universal_positivity : A.PositiveOnAll ↔ A.IsQuotient :=
  ⟨fun h => A.universal_symmetry.mp (A.symmetric_of_positive h), A.positive_of_quotient⟩

end OnPairs

end MatroidTests

end
end CommutingLifts
