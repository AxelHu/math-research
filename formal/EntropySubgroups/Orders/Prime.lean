import EntropySubgroups.Countable.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Exact distance from subgroups in prime order

The two endpoint subgroups discard none or all of the information.
The prime-order hypothesis excludes any intermediate subgroup.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss

namespace EntropySubgroups.Orders

variable {Ω G : Type*} [AddCommGroup G] (w : Ω → ℝ) (Y : Ω → G)

theorem countableGap_bot :
    countableGap w Y ⊥ = countableEntropy w Y / 2 := by
  have h : countableEntropy w (fun i => QuotientAddGroup.mk' (⊥ : AddSubgroup G) (Y i)) =
      countableEntropy w Y := by
    apply countable_fibres
    intro i j
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_bot, sub_eq_zero]
  rw [countableGap, h, AddSubgroup.card_bot, Nat.cast_one, log_one]
  ring

theorem countableGap_top (hs : HasSum w 1) :
    countableGap w Y ⊤ = (log (Nat.card G) - countableEntropy w Y) / 2 := by
  let Z := fun i => QuotientAddGroup.mk' (⊤ : AddSubgroup G) (Y i)
  have heq (i j) : Z i = Z j := QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_top _)
  have ha (i) : countableAtom w Z i = 1 := by
    simp only [countableAtom, if_pos (heq _ _), hs.tsum_eq]
  have hz : countableEntropy w Z = 0 := by simp [countableEntropy, ha]
  rw [countableGap, AddSubgroup.card_top, hz, zero_add]

/-- The optimal separation parameter is half the smaller of the entropy
and the gap from full entropy. Primality of the cardinal implies finiteness. -/
theorem away_prime_iff (hs : HasSum w 1) (hp : (Nat.card G).Prime) (d : ℝ) :
    Away w Y d ↔ d ≤ min (countableEntropy w Y)
      (log (Nat.card G) - countableEntropy w Y) / 2 := by
  letI : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
  letI : Fact (Nat.card G).Prime := ⟨hp⟩
  rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2), le_min_iff,
    ← countableGap_bot, ← countableGap_top w Y hs]
  constructor
  · exact fun h => ⟨h ⊥ inferInstance, h ⊤ inferInstance⟩
  · intro h V _
    rcases V.eq_bot_or_eq_top_of_prime_card with rfl | rfl
    · exact h.1
    · exact h.2

theorem away_prime (hs : HasSum w 1) (hp : (Nat.card G).Prime) :
    Away w Y (min (countableEntropy w Y) (log (Nat.card G) - countableEntropy w Y) / 2) :=
  (away_prime_iff w Y hs hp _).mpr le_rfl

end EntropySubgroups.Orders
