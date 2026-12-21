import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Weights and exclusion of a zero half-spin difference

The input about triality is conjugacy of a characteristic polynomial at
one point. The exclusion of zero is proved from this conjugacy, the
half-spin weights and a single expanding Cartan coordinate.
-/

namespace TrialitySlices

open Finset

abbrev Cartan := Fin 4 → ℂ

/-- Indices at which the sign in the half-weight is negative. -/
noncomputable def spinWeight (z : Cartan) (s : Finset (Fin 4)) : ℂ :=
  (∏ i ∈ univ \ s, z i) * ∏ i ∈ s, (z i)⁻¹

noncomputable def posChar (z : Cartan) : ℂ :=
  ∑ s ∈ univ.powerset, if Even s.card then spinWeight z s else 0

noncomputable def negChar (z : Cartan) : ℂ :=
  ∑ s ∈ univ.powerset, if Even s.card then 0 else spinWeight z s

theorem spin_difference (z : Cartan) :
    posChar z - negChar z = ∏ i, (z i - (z i)⁻¹) := by
  rw [posChar, negChar, ← sum_sub_distrib, prod_sub z (fun i ↦ (z i)⁻¹)]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases h : Even s.card
  · simp only [h, if_true, sub_zero, Even.neg_one_pow h, one_mul, spinWeight]
  · simp only [h, if_false, zero_sub, Odd.neg_one_pow (Nat.not_even_iff_odd.mp h),
      one_mul, neg_mul, spinWeight]

noncomputable def vectorAtOne (z : Cartan) : ℂ :=
  ∏ i, ((1 - z i ^ 2) * (1 - (z i)⁻¹ ^ 2))

theorem square_difference (z : Cartan) (hz : ∀ i, z i ≠ 0) :
    vectorAtOne z = (posChar z - negChar z) ^ 2 := by
  have hpair : ∀ a : ℂ, a ≠ 0 →
      (1 - a ^ 2) * (1 - a⁻¹ ^ 2) = -((a - a⁻¹) ^ 2) := by
    intro a ha
    field_simp
    ring
  rw [vectorAtOne, spin_difference]
  simp_rw [fun i ↦ hpair (z i) (hz i), ← neg_one_mul ((_ - _) ^ 2)]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
  norm_num

private theorem norm_prod_unit (z : Cartan) (hu : ∀ i, i ≠ 0 → ‖z i‖ = 1)
    (s : Finset (Fin 4)) : ‖∏ i ∈ s, z i‖ = if 0 ∈ s then ‖z 0‖ else 1 := by
  rw [norm_prod]
  split
  next h =>
    exact prod_eq_single_of_mem 0 h (fun i _ hi ↦ hu i hi)
  next h =>
    exact prod_eq_one (fun i hi ↦ hu i (fun he ↦ h (he ▸ hi)))

theorem norm_spinWeight (z : Cartan) (hu : ∀ i, i ≠ 0 → ‖z i‖ = 1)
    (s : Finset (Fin 4)) :
    ‖spinWeight z s‖ = if 0 ∈ s then ‖z 0‖⁻¹ else ‖z 0‖ := by
  rw [spinWeight, prod_inv_distrib, norm_mul, norm_inv,
    norm_prod_unit z hu, norm_prod_unit z hu]
  by_cases hs : 0 ∈ s <;> simp [hs]

/-- Characteristic polynomial at one on the even half-spin module.
The scalar `w` records the choice of lift. -/
noncomputable def halfAtOne (w : ℂ) (z : Cartan) : ℂ :=
  ∏ s ∈ univ.powerset, if Even s.card then 1 - w * spinWeight z s else 1

theorem halfAtOne_ne {z : Cartan} {w : ℂ}
    (hw : ‖w‖ = 1) (hexp : 1 < ‖z 0‖) (hu : ∀ i, i ≠ 0 → ‖z i‖ = 1) :
    halfAtOne w z ≠ 0 := by
  unfold halfAtOne
  refine prod_ne_zero_iff.mpr fun s _ ↦ ?_
  split
  · apply sub_ne_zero.mpr
    intro h
    have hn := congrArg norm h
    rw [norm_one, norm_mul, hw, one_mul, norm_spinWeight z hu] at hn
    split at hn
    · exact (inv_lt_one_of_one_lt₀ hexp).ne hn.symm
    · exact hexp.ne hn
  · exact one_ne_zero

/-- This is the only place where the characteristic-polynomial
conjugacy supplied by the arithmetic group is used. -/
theorem distinct_characters {z : Cartan} {w : ℂ}
    (hw : ‖w‖ = 1) (hexp : 1 < ‖z 0‖) (hu : ∀ i, i ≠ 0 → ‖z i‖ = 1)
    (σ : ℂ →+* ℂ) (hσ : σ (vectorAtOne z) = halfAtOne w z) :
    posChar z ≠ negChar z := by
  have hz : ∀ i, z i ≠ 0 := by
    intro i
    by_cases hi : i = 0
    · rw [hi]
      exact norm_pos_iff.mp (zero_lt_one.trans hexp)
    · exact norm_pos_iff.mp (by rw [hu i hi]; exact zero_lt_one)
  intro he
  apply halfAtOne_ne hw hexp hu
  rw [← hσ, square_difference z hz, he, sub_self, zero_pow (by decide : 2 ≠ 0), map_zero]

end TrialitySlices
