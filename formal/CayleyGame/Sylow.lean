import CayleyGame.Odd
import Mathlib.GroupTheory.Transfer

/-! # A cyclic Sylow two-subgroup suffices -/

namespace CayleyGame

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

/-- Any cyclic quotient with odd kernel gives an odd multiple. -/
theorem cyclic_refutation (N : Subgroup H) [N.Normal] [IsCyclic (H ⧸ N)]
    (hn : Odd (Nat.card N)) : ∃ v : List (Row H), Refutation v := by
  letI : Fintype N := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨v, hv, hm⟩ := cyclic_lift N
  exact ⟨v, refutation_of_multiple hv hm hn.pow⟩

/-- Apply Burnside's normal complement theorem to the smallest prime
when the order is even. Odd order is covered directly by orbit lifting. -/
theorem cyclic_sylow_refutation (P : Sylow 2 H) [hP : IsCyclic P] :
    ∃ v : List (Row H), Refutation v := by
  by_cases ho : Odd (Fintype.card H)
  · exact odd_refutation ho
  have hp : (Nat.card H).minFac = 2 := by
    rw [Nat.minFac_eq_two_iff, Nat.card_eq_fintype_card, ← even_iff_two_dvd]
    exact Nat.not_odd_iff_even.mp ho
  let he := hP.normalizer_le_centralizer hp
  let N := (MonoidHom.transferSylow P he).ker
  let e : H ⧸ N ≃* P := (MonoidHom.ker_transferSylow_isComplement' P he).symm.QuotientMulEquiv
  letI : IsCyclic (H ⧸ N) := isCyclic_of_surjective e.symm e.symm.surjective
  apply cyclic_refutation N
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact MonoidHom.not_dvd_card_ker_transferSylow P he

end CayleyGame
