module
public import CommutingLifts.ModularDefectInduced
public import CommutingLifts.CumulantsSchur

/-!
# Symmetric group action and the two Young averaging identities on each quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V K L M N : Type*} [Field K] [LinearOrder V] [Fintype V]
    [LinearOrder L] [Fintype L] [LinearOrder M] [Fintype M] [LinearOrder N] [Fintype N]
    {A : Stock V L} {B : Stock V M} {D : Stock V N}
    {P : Matrix B.Word A.Word K} {Q : Matrix D.Word B.Word K}
    {W : Board V}

namespace Trial

variable {a b j : V} (S : Trial K W a b j) (k : ℕ)

open Stock

theorem induced_id {R : Matrix A.Word A.Word K} (h : A.Natural A R) (he : R = 1)
    (u : S.excess A k) : S.induced k h u = u := by
  obtain ⟨v,_,e⟩ := u.property
  apply Subtype.ext
  rw [S.induced_value k h u e, middleMap,Lift.identity _ _ h he,e]

theorem induced_comp {R : Matrix D.Word A.Word K}
    (hr : A.Natural D R) (hq : B.Natural D Q) (hp : A.Natural B P) (he : R = Q*P)
    (u : S.excess A k) :
    S.induced k hr u = S.induced k hq (S.induced k hp u) := by
  obtain ⟨v,_,e⟩ := u.property
  apply Subtype.ext
  rw [S.induced_value k hr u e,
    S.induced_value k hq _ (S.induced_value k hp u e).symm]
  exact congrArg (S.boundaries D k).mkQ
    (Lift.compose (S.G A) (S.G B) (S.G D) _ hr hq hp he v)

theorem induced_sum {ι : Type*} [Fintype ι] {R : ι → Matrix B.Word A.Word K}
    (hp : A.Natural B P) (hr : ∀ i, A.Natural B (R i)) (he : P = ∑ i, R i)
    (u : S.excess A k) : S.induced k hp u = ∑ i, S.induced k (hr i) u := by
  obtain ⟨v,_,e⟩ := u.property
  apply Subtype.ext
  rw [S.induced_value k hp u e,Submodule.coe_sum,middleMap,
    Lift.collect (S.G A) (S.G B) _ hp hr he, map_sum]
  exact sum_congr rfl fun i _ => (S.induced_value k (hr i) u e).symm

def rep : Perm V →* Module.End K (S.excess (standard V) k) where
  toFun σ := S.induced k (act_nat K σ)
  map_one' := LinearMap.ext (S.induced_id k (act_nat K _) (act_id K V))
  map_mul' g f := LinearMap.ext
    (S.induced_comp k (act_nat K _) (act_nat K g) (act_nat K f) (act_mul_matrix K g f))

variable (w : V → L)

def raise := S.induced k (up_nat K w)
def lower := S.induced k (down_nat K w)

theorem lower_raise (u : S.excess (inventory w) k) :
    S.lower k w (S.raise k w u) = (Fintype.card (young w) : K) • u := by
  let h := (down_nat K w).compose (up_nat K w)
  rw [lower,raise, ← S.induced_comp k h _ _ rfl,
    S.induced_sum k h (fun _ : young w => Natural.id (K := K) (inventory w)) (down_up K w)]
  simp_rw [S.induced_id k (Natural.id (K := K) (inventory w)) rfl]
  rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul K]

theorem raise_lower (u : S.excess (standard V) k) :
    S.raise k w (S.lower k w u) = ∑ g : young w, S.rep k g.val u := by
  let h := (up_nat K w).compose (down_nat K w)
  rw [raise, lower, ← S.induced_comp k h _ _ rfl]
  exact S.induced_sum k h (fun g : young w => act_nat K g.val) (up_down K w) u

theorem rank [CharZero K] :
    finrank K (Schur.fixed (S.rep k) (young w)) = finrank K (S.excess (inventory w) k) :=
  Schur.fixed_rank (S.rep k) _ (S.raise k w) (S.lower k w)
    (S.lower_raise k w) (S.raise_lower k w)

end Trial

end Board

end ModularDefect

end
end CommutingLifts
