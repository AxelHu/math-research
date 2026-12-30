module
public import CommutingLifts.MatroidTestsAction
public import CommutingLifts.CumulantsFrobenius

/-!
# A graded equivariant injection and the fixed dimensions of both sides
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix Degree Coordinate Grid Stock
namespace Flats

variable {s d : ℕ} {K : Type*} [Field K]
    {V C T : Type*} [Fintype V] [Fintype C] [Fintype T]
    [LinearOrder V] [LinearOrder C] [LinearOrder T]
    {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    [LinearOrder L] [LinearOrder M] [LinearOrder N]
    {R U : Type*} [SemilatticeInf R] [OrderTop R] [SemilatticeInf U] [OrderTop U]
    {g : Grid V C T} (S : Slice K s d) (D : g.Setting s)
    (F : Flats s d R) (G : Flats s d U)
    {A : Stock V L} {B : Stock V M} {Z : Stock V N}
    {P : Matrix B.Word A.Word K} {Q : Matrix Z.Word B.Word K}


variable (j : ℕ)

abbrev Space := F.H S D (standard V) j

def rep : Perm V →* Module.End K (F.Space S D j) where
  toFun σ := F.onTop S D j (act_nat K σ)
  map_one' := by
    rw [F.on_equal S D j (act_id K V) (act_nat K 1) (Natural.id (standard V))]
    exact LinearMap.ext (F.on_id S D j (standard V))
  map_mul' σ τ := by
    rw [F.on_equal S D j (act_mul_matrix K σ τ) (act_nat K (σ * τ))
      ((act_nat K σ).compose (act_nat K τ))]
    exact LinearMap.ext (F.on_comp S D j _ _)

theorem standardize (u : V → L) (x : F.H S D (inventory u) j) :
    F.onTop S D j (down_nat K u) (F.onTop S D j (up_nat K u) x) =
      (Fintype.card (young u) : K) • x := by
  rw [← F.on_comp]
  rw [F.on_sum S D j (fun _ : young u => 1) (fun _ => Natural.id (inventory u))
    (down_up K u)]
  simp_rw [F.on_id]
  rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem trace_formula (u : V → L) (x : F.Space S D j) :
    F.onTop S D j (up_nat K u) (F.onTop S D j (down_nat K u) x) =
      ∑ σ : young u, F.rep S D j σ.val x := by
  rw [← F.on_comp]
  exact F.on_sum S D j (fun σ : young u => action K σ.val)
    (fun σ => act_nat K σ.val) (up_down K u) _ x

theorem equivariance (h : F.Stronger G) (σ : Perm V) (x : G.Space S D j) :
    F.rep S D j σ (F.includeH S D G j h (standard V) x) =
      F.includeH S D G j h (standard V) (G.rep S D j σ x) :=
  F.intertwined S D G j h (act_nat K σ) x

variable [Fintype R] [Fintype U]

theorem include_injective (h : F.Stronger G) (A : Stock V L) :
    Function.Injective (F.includeH S D G j h A) :=
  F.injective S (D.F A K) G (D.w A) j (g.grade A D.c D.b D.ok) h

theorem frobenius [CharZero K] (u : V → L) :
    (finrank K (Schur.fixed (F.rep S D j) (young u)) : ℤ) =
      F.coefficient (D.w (inventory u)) j := by
  rw [Schur.fixed_rank _ _ (F.onTop S D j (up_nat K u)) (F.onTop S D j (down_nat K u))
    (F.standardize S D j u) (F.trace_formula S D j u)]
  exact F.rank_top S (D.F _ K) _ j (g.grade (inventory u) D.c D.b D.ok)

end Flats

end MatroidTests

end
end CommutingLifts
