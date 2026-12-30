module

public import PriceWitt.Weights

/-! Positive powers and congruences for the monoid of a finite field. -/

@[expose] public section
namespace PhasePrices.Witt

variable {K : Type*} [Field K] [Fintype K] {n m p a : ℕ}

theorem ExponentsEq.modEq (h : ExponentsEq K n m) :
    n ≡ m [MOD Fintype.card K - 1] := by
  obtain ⟨u, v, huv⟩ := h.common
  simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using
    congrArg (· % (Fintype.card K - 1)) huv

theorem ExponentsEq.of_pos (hn : 0 < n) (hm : 0 < m)
    (h : n ≡ m [MOD Fintype.card K - 1]) : ExponentsEq K n m := by
  intro z
  by_cases hz : z = 0
  · rw [hz, zero_pow hn.ne', zero_pow hm.ne']
  exact pow_eq_pow_of_modEq h (FiniteField.pow_card_sub_one_eq_one _ hz)

theorem ExponentsEq.iff_pos (ha : Fintype.card K = p^a) (hm : 0 < m) :
    ExponentsEq K n m ↔ 0 < n ∧ 0 < m ∧ n ≡ m [MOD p^a - 1] := by
  rw [← ha]
  exact ⟨fun h => ⟨Nat.pos_of_ne_zero (mt h.zero.mp hm.ne'), hm, h.modEq⟩,
    fun h => ExponentsEq.of_pos h.1 h.2.1 h.2.2⟩

theorem ExponentsEq.iff_card (ha : Fintype.card K = p^a) :
    ExponentsEq K n m ↔ (n = 0 ∧ m = 0) ∨ (0 < n ∧ 0 < m ∧ n ≡ m [MOD p^a - 1]) := by
  by_cases hm : m = 0
  · subst m
    exact ⟨fun h => Or.inl ⟨h.zero.mpr rfl, rfl⟩, fun h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h, _⟩
      · exact fun _ => rfl
      omega⟩
  simp [hm, ExponentsEq.iff_pos ha (Nat.pos_of_ne_zero hm)]

end PhasePrices.Witt
