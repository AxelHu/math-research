module
public import PriceImaginary.Family
public import PriceImaginary.Missing
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rotation and reflection witnesses in a finite field
-/

@[expose] public section

namespace PhasePrices.Imaginary.Roots

open Finset

variable {K : Type*} [Field K] {k : ℕ}

/-- We retain the actual subgroup type so that the matching is a permutation,
rather than an arbitrary relation on a list of field elements. -/
abbrev GroupOf (K : Type*) [Field K] (k : ℕ) := ↥(rootsOfUnity k K)

def val (x : GroupOf K k) : K := x.val.val

theorem val_injective : Function.Injective (val (K := K) (k := k)) :=
  fun _ _ h => Subtype.ext (Units.val_injective h)

theorem val_ne (x : GroupOf K k) : val x ≠ 0 := x.val.ne_zero

theorem val_pow (x : GroupOf K k) : val x ^ k = 1 :=
  (mem_rootsOfUnity' ..).mp x.property

variable [Fintype K]

/-- Cyclicity supplies the primitive element required by the construction. -/
theorem exists_primitive (hd : k ∣ Fintype.card K - 1) :
    ∃ r : K, IsPrimitiveRoot r k := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hg
  obtain ⟨d, hd⟩ := hd
  have hp : IsPrimitiveRoot (g : K) (Fintype.card K - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have hn : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨_, hp.pow hn (hd.trans (mul_comm k d))⟩

variable [DecidableEq K]

noncomputable scoped instance groupEnumeration : Fintype (GroupOf K k) :=
  Fintype.ofFinite _

omit [Fintype K] [DecidableEq K] in
theorem half_sign {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 0 < k) :
    r ^ k = -1 :=
  (hr.pow (by omega) (mul_comm 2 k)).eq_neg_one_of_two_right

/-- At a column in the index-two subgroup, rotate by its letter.
At an outside column, reflect the product through r. -/
noncomputable def exchange {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 0 < k)
    (t : GroupOf K (2*k)) (z : GroupOf K k) : GroupOf K k := by
  let a := val z * val t
  have ha : a ≠ 0 := mul_ne_zero (val_ne z) (val_ne t)
  have hr₀ := hr.ne_zero (by omega)
  by_cases he : val t ^ k = 1
  · refine ⟨Units.mk0 a ha, (mem_rootsOfUnity' ..).mpr ?_⟩
    change a ^ k = 1
    rw [show a = val z * val t from rfl, mul_pow, val_pow, he, one_mul]
  · have ht : val t ^ k = -1 := by
      apply (sq_eq_one_iff.mp ?_).resolve_left he
      rw [← pow_mul, mul_comm k 2, val_pow]
    refine ⟨Units.mk0 (r / a) (div_ne_zero hr₀ ha), (mem_rootsOfUnity' ..).mpr ?_⟩
    change (r / a) ^ k = 1
    rw [div_pow, half_sign hr hk, show a = val z * val t from rfl, mul_pow, val_pow, ht]
    simp

omit [Fintype K] in
theorem exchange_val {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 0 < k)
    (t : GroupOf K (2*k)) (z : GroupOf K k) :
    val (exchange hr hk t z) = if val t ^ k = 1 then val z * val t else r / (val z * val t) := by
  by_cases ht : val t ^ k = 1
  · simp only [exchange, dite_eq_left ht, ite_eq_left ht]; rfl
  · simp only [exchange, dite_eq_right ht, ite_eq_right ht]; rfl

noncomputable def matching {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 0 < k)
    (t : GroupOf K (2*k)) : Equiv.Perm (GroupOf K k) :=
  Equiv.ofBijective (exchange hr hk t) <| Finite.injective_iff_bijective.mp (by
    intro x y h
    apply val_injective
    have he := congrArg val h
    rw [exchange_val, exchange_val] at he
    have hn := hr.ne_zero (by omega)
    split at he
    · exact mul_right_cancel₀ (val_ne t) he
    · rw [div_eq_mul_inv, div_eq_mul_inv] at he
      exact mul_right_cancel₀ (val_ne t) (inv_inj.mp (mul_left_cancel₀ hn he)))

theorem matching_identity {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 0 < k)
    (t : GroupOf K (2*k)) (z : GroupOf K k) :
    let q := val (matching hr hk t z)
    r / val z + val z * val t ^ 2 = (q + r / q) * val t := by
  change _ = (val (exchange hr hk t z) + r / val (exchange hr hk t z)) * val t
  rw [exchange_val]
  have hn := hr.ne_zero (by omega)
  have hx := val_ne z
  have hy := val_ne t
  split <;> field_simp
  ring

omit [DecidableEq K] in
theorem nonzero_sum_squares {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 3 ≤ k)
    {b : K} (hb : b ≠ 0) : ∑ z : GroupOf K k, (val z + b / val z) ^ 2 ≠ 0 := by
  let g : GroupOf K k := by
    refine ⟨Units.mk0 (r ^ 2) (pow_ne_zero _ (hr.ne_zero (by omega))),
      (mem_rootsOfUnity' ..).mpr ?_⟩
    exact (hr.pow (by omega) rfl).pow_eq_one
  let w := (Units.coeHom K).comp (rootsOfUnity k K).subtype
  have hw : orderOf (w g) = k :=
    IsPrimitiveRoot.iff_orderOf.mp (hr.pow (by omega) rfl)
  have hz : ∑ z : GroupOf K k, val z ^ 2 = 0 :=
    sum_power_eq_zero w g (by rw [hw]; exact Nat.not_dvd_of_pos_of_lt (by decide) hk)
  have hi : ∑ z : GroupOf K k, (val z)⁻¹ ^ 2 = 0 := by
    have he : ∀ z : GroupOf K k, (val z)⁻¹ = val z⁻¹ := by
      intro z
      exact (Units.val_inv_eq_inv_val z.val).symm
    simp_rw [he]
    exact (Equiv.sum_comp (Equiv.inv (GroupOf K k)) (fun z => val z ^ 2)).trans hz
  have he (z : GroupOf K k) :
      (val z + b / val z) ^ 2 = val z ^ 2 + 2*b + b^2 * (val z)⁻¹ ^ 2 := by
    have hn := val_ne z
    field_simp
    ring
  have hr' : IsPrimitiveRoot (r ^ 2) k := hr.pow (by omega) rfl
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2*k) := ⟨by omega⟩
  have hcast := hr.neZero'.out
  push_cast at hcast
  have hc : Fintype.card (GroupOf K k) = k :=
    Nat.card_eq_fintype_card.symm.trans hr'.card_rootsOfUnity
  simp_rw [he, sum_add_distrib, hz, ← mul_sum, hi, sum_const, card_univ, hc, nsmul_eq_mul]
  rw [zero_add, mul_zero, add_zero, ← mul_assoc]
  exact mul_ne_zero hcast hb

omit [DecidableEq K] in
theorem nonzero_squares {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 3 ≤ k) :
    ∑ z : GroupOf K k, (val z + r / val z) ^ 2 ≠ 0 :=
  nonzero_sum_squares hr hk (hr.ne_zero (by omega))

end PhasePrices.Imaginary.Roots
