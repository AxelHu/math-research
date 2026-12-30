module
public import CommutingLifts.EndpointFusionGaussian

/-!
# Divided differences for the inversion of the marked summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Series

variable {K : Type*} [Field K]

/-- The coefficient of a value in the top divided difference. -/
def weight (z : ℕ → K) (s : Finset ℕ) (i : ℕ) : K :=
  (∏ k ∈ s.erase i, (z i - z k))⁻¹

theorem delete (z : ℕ → K) (s : Finset ℕ) (hz : Set.InjOn z s)
    {a : ℕ} (ha : a ∈ s) :
    (∑ i ∈ s, (z i - z a) * weight z s i) = ∑ i ∈ s.erase a, weight z (s.erase a) i := by
  rw [← sum_erase_add _ _ ha, sub_self, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hia, his⟩ := mem_erase.mp hi
  have hn : z i - z a ≠ 0 := sub_ne_zero.mpr (fun h => hia (hz his ha h))
  have hai : a ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hia, ha⟩
  unfold weight
  rw [← mul_prod_erase _ _ hai, erase_right_comm, mul_inv_rev, mul_left_comm,
     mul_inv_cancel₀ hn, mul_one]

/-- Interpolation of the constant function by deleting either of two nodes. -/
theorem constant (z : ℕ → K) (s : Finset ℕ) (hz : Set.InjOn z s)
    (hs : s.Nonempty) :
    ∑ i ∈ s, weight z s i = if s.card = 1 then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp he
      simp [weight]
    have hc := card_pos.mpr hs
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < s.card) i
    have val : ∀ k ∈ s, (∑ l ∈ s, (z l - z k) * weight z s l) =
        if s.card - 1 = 1 then 1 else 0 := by
      intro k hk
      have ht := erase_ssubset hk
      rw [delete z s hz hk, ih _ ht (hz.mono ht.1) (card_pos.mp (by
        rw [card_erase_of_mem hk]
        omega)), card_erase_of_mem hk]
    have hn : z j - z i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hz hj hi h))
    rw [ite_eq_right he, ← mul_right_inj' hn, mul_zero, mul_sum]
    calc
      _ = (∑ l ∈ s, (z l - z i) * weight z s l) -
          (∑ l ∈ s, (z l - z j) * weight z s l) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [val i hi, val j hj, sub_self]

end Series

end EndpointFusion

end
end CommutingLifts
