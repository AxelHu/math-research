module
public import CommutingLifts.CumulantsFixed
public import CommutingLifts.CumulantsYoung

/-!
# One representation realizing the shifted cumulant in every inventory
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open Equiv Matrix MvPolynomial ColorTable Restrictions PairTable Elimination Degree Coordinate
open scoped Classical

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ}

namespace Setting

variable {L M N K : Type*} [LinearOrder L] [LinearOrder M] [LinearOrder N]
    [Fintype L] [Fintype M] [Fintype N] [Field K] (D : g.Setting s)
    (A : Stock V L) (B : Stock V M) (U : Stock V N)

open Stock Module
variable (d : ℕ)

abbrev RSpace (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] := D.H (standard V) K d

/-- The actual symmetric-group representation in degree d. -/
def rep (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    Perm V →* Module.End K (D.RSpace d K) where
  toFun σ := D.onTop d (act_nat K σ)
  map_one' := by
    rw [D.on_equal d (act_id K V) (act_nat K 1) (Natural.id (standard V))]
    exact LinearMap.ext (D.on_id d (standard V) K)
  map_mul' σ τ := by
    rw [D.on_equal d (act_mul_matrix K σ τ) (act_nat K (σ * τ))
      ((act_nat K σ).compose (act_nat K τ))]
    exact LinearMap.ext (D.on_comp d _ _)

theorem standardize (u : V → L) (x : D.H (inventory u) K d) :
    D.onTop d (down_nat K u) (D.onTop d (up_nat K u) x) =
      (Fintype.card (young u) : K) • x := by
  rw [← D.on_comp]
  rw [D.on_sum d (fun _ : young u => 1) (fun _ => Natural.id (inventory u))
    (down_up K u)]
  simp_rw [D.on_id]
  rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem trace_formula (u : V → L) (x : D.RSpace d K) :
    D.onTop d (up_nat K u) (D.onTop d (down_nat K u) x) =
      ∑ σ : young u, D.rep d K σ.val x := by
  rw [← D.on_comp]
  exact D.on_sum d (fun σ : young u => action K σ.val)
    (fun σ => act_nat K σ.val) (up_down K u) _ x

variable [CharZero K]

/-- Frobenius characteristic in the monomial convention. A single
representation works for every alphabet and every multiplicity vector. -/
theorem frobenius (u : V → L) :
    (finrank K (Schur.fixed (D.rep d K) (young u)) : ℤ) =
      g.coeff (inventory u) D.c D.b d := by
  rw [Schur.fixed_rank _ _ (D.onTop d (up_nat K u)) (D.onTop d (down_nat K u))
    (D.standardize d u) (D.trace_formula d u)]
  exact g.characteristic (inventory u) D.c D.b D.ok d

end Setting
end Grid

end Cumulants

end
end CommutingLifts
