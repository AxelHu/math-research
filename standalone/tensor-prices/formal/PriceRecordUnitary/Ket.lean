module

public import PriceRecordUnitary.Normalized

/-! Full normalized coefficient arrays. The expanded action sums over
both copies of every recorded input alphabet, including zero entries.
The matrix slices used for recovery are exactly that action. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

/-- Coefficient at whole-word labels x,y and readout labels r,s. -/
def ket (R : A → A → J → C) (f : A → A → UnitAddCircle)
    (x y : A) (r s : J → C) : ℂ :=
  (Fintype.card A : ℂ)⁻¹ *
    (if R x y = r ∧ R x y = s then wave (f x y) else 0)

theorem ket_sum [DecidableEq J]
    (R : A → A → J → C) (f : A → A → UnitAddCircle) (x y : A)
    (a : (J → C) → (J → C) → ℂ) :
    (∑ r, ∑ s, ket R f x y r s * a r s) =
      (Fintype.card A : ℂ)⁻¹ * wave (f x y) * a (R x y) (R x y) := by
  rw [sum_eq_single_of_mem (R x y) (mem_univ _),
    sum_eq_single_of_mem (R x y) (mem_univ _)]
  · simp only [ket,and_self,ite_true]
  · intro s _ hs
    simp [ket,Ne.symm hs]
  · intro r _ hr
    simp [ket,Ne.symm hr]

theorem ket_norm [DecidableEq J] [Nonempty A] (R : A → A → J → C)
    (f : A → A → UnitAddCircle) :
    (∑ x, ∑ y, ∑ r, ∑ s, ‖ket R f x y r s‖ ^ 2) = 1 := by
  have h (x y : A) : (∑ r, ∑ s, ‖ket R f x y r s‖ ^ 2) =
      (Fintype.card A : ℝ)⁻¹ ^ 2 := by
    rw [sum_eq_single_of_mem (R x y) (mem_univ _),
      sum_eq_single_of_mem (R x y) (mem_univ _)]
    · simp [ket,wave]
    · intro s _ hs
      simp [ket,Ne.symm hs]
    · intro r _ hr
      simp [ket,Ne.symm hr]
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc,← pow_two,← mul_pow,mul_inv_cancel₀ hn,one_pow]

/-- The full tensor product of the local ket maps, with independent
indices for each duplicated readout. -/
def Action [DecidableEq J] (R : A → A → J → C) (S : B → B → J → D)
    (f : A → A → UnitAddCircle) (g : B → B → UnitAddCircle)
    (U V : Gate A B) (M N : J → Gate C D) : Prop :=
  ∀ (z w : B) (p q : J → D),
    (∑ x, ∑ y, ∑ r, ∑ s, ket R f x y r s *
      (U.M z x * V.M w y * ∏ j, (M j).M (p j) (r j) * (N j).M (q j) (s j))) =
        ket S g z w p q

theorem action_iff [DecidableEq J] :
    Action R S f g U V M N ↔ NormalMaps R S f g U V M N := by
  rw [normal_iff_entries]
  have hc (z w : B) (p q : J → D) :
      (∑ x, ∑ y, ∑ r, ∑ s, ket R f x y r s *
        (U.M z x * V.M w y * ∏ j, (M j).M (p j) (r j) * (N j).M (q j) (s j))) =
      (∑ y, (∑ x, U.M z x * ((Fintype.card A : ℂ)⁻¹ *
        (wave (f x y) * ∏ j, (M j).M (p j) (R x y j) * (N j).M (q j) (R x y j)))) *
        V.M w y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [ket_sum]
    ac_rfl
  constructor
  · intro h p q z w
    rw [← hc]
    exact h z w p q
  · intro h z w p q
    rw [hc]
    exact h p q z w

end PhasePrices.RecordUnitary
