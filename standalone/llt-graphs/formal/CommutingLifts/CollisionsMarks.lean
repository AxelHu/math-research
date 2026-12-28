module
public import CommutingLifts.CollisionsRegular

/-!
# The Young ranks count exactly the tableaux up to the truncation degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

namespace Carries
open Matrix
variable {K U W : Type*} [Field K] [Fintype U] {P : Matrix W U K}
    {A : Submodule K (U → K)} {B : Submodule K (W → K)}

def restrict (h : Carries P A B) := P.mulVecLin.restrict (p := A) (q := B) fun _ hx => h hx

theorem value (h : Carries P A B) (x : A) : (restrict h x).val = P *ᵥ x.val := rfl

theorem faithful (h : Carries P A B) (hp : Function.Injective P.mulVec) :
    Function.Injective (restrict h) :=
  fun _ _ e => Subtype.ext (hp (congrArg Subtype.val e))

end Carries

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical
namespace Regular

variable {K V W T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W]


variable [LinearOrder T] [LinearOrder C] [Fintype T] [Fintype C]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (hc : Function.Injective D.c)
    (π : Part s) (u : T → K) (n : ℕ)


variable [LinearOrder L] [Fintype L] (w : V → L)

def raise : Bridge.levels D (inventory w) u π n →ₗ[K] piece D π u n :=
  (Bridge.natural_levels D hc (up_nat K w) π u n).restrict

def lower : piece D π u n →ₗ[K] Bridge.levels D (inventory w) u π n :=
  (Bridge.natural_levels D hc (down_nat K w) π u n).restrict

theorem lower_raise (x : Bridge.levels D (inventory w) u π n) :
    lower D hc π u n w (raise D hc π u n w x) = (Fintype.card (young w) : K) • x := by
  apply Subtype.ext
  change down K w *ᵥ (up K w *ᵥ x.val) = (Fintype.card (young w) : K) • x.val
  rw [mulVec_mulVec,down_up,Matrix.sum_mulVec]
  simp only [one_mulVec,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

theorem raise_lower (x : piece D π u n) :
    raise D hc π u n w (lower D hc π u n w x) =
      ∑ σ : young w, fiber D hc π u n σ.val x := by
  apply Subtype.ext
  rw [Submodule.coe_sum,raise,lower,Carries.value,Carries.value,mulVec_mulVec,up_down,
    Matrix.sum_mulVec]
  rfl

variable [CharZero K]

theorem young_rank (hu : Bridge.RegularAt D u π) :
    finrank K (Schur.fixed (fiber D hc π u n) (young w)) =
      Fintype.card {i // D.w (inventory w) π i ≤ n} := by
  rw [Schur.fixed_rank _ _ (raise D hc π u n w) (lower D hc π u n w)
    (lower_raise D hc π u n w) (raise_lower D hc π u n w)]
  exact Bridge.level_rank D _ hc hu n

end Regular

end Collisions

end
end CommutingLifts
