import Mathlib.RingTheory.RootsOfUnity.Complex

/-! All roots of a unit complex number, with their power sums. -/

noncomputable section
namespace AtomicProfiles
open Finset

variable {m : ℕ} {ω : ℂ}

lemma unit_of_power {z : ℂ} (hm : 0 < m) (he : z^m = ω) (hω : ‖ω‖ = 1) :
    ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow, he, hω, one_pow]

structure Frequencies (m : ℕ) (ω : ℂ) where
  freq : Finset ℂ
  size : freq.card = m
  roots : ∀ z : ℂ, z ∈ freq ↔ z^m = ω
  cancel : ∀ r : ℕ, 0 < r → r < m → ∑ z ∈ freq, (z⁻¹)^r = 0

lemma Frequencies.exists (hm : 0 < m) (hω : ‖ω‖ = 1) :
    Nonempty (Frequencies m ω) := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  have hω₀ : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  let a := Complex.exp (Complex.log ω / m)
  have ha : a^m = ω := by
    unfold a
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hm.ne'),
      Complex.exp_log hω₀]
  have ha₀ : a ≠ 0 := Complex.exp_ne_zero _
  let ξ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hξ : IsPrimitiveRoot ξ m := Complex.isPrimitiveRoot_exp m hm.ne'
  let c := fun j : ℕ => a * ξ^j
  have hi : Set.InjOn c (range m : Set ℕ) := by
    intro i hi j hj he
    exact hξ.pow_inj (mem_range.mp hi) (mem_range.mp hj) (mul_left_cancel₀ ha₀ he)
  refine ⟨⟨(range m).image c, by rw [card_image_of_injOn hi, card_range], ?_, ?_⟩⟩
  · intro z
    rw [mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      unfold c
      rw [mul_pow, ha, ← pow_mul, Nat.mul_comm,
        pow_mul, hξ.pow_eq_one, one_pow, mul_one]
    · intro hz
      have hr : (z/a)^m = 1 := by rw [div_pow, hz, ha, div_self hω₀]
      obtain ⟨i, hi', he⟩ := hξ.eq_pow_of_pow_eq_one hr
      exact ⟨i, mem_range.mpr hi', by unfold c; rw [he, mul_div_cancel₀ _ ha₀]⟩
  · intro r hr hrm
    have hd : (ξ⁻¹)^r ≠ 1 := by
      rw [inv_pow]
      intro h
      apply Nat.not_dvd_of_pos_of_lt hr hrm
      apply (hξ.pow_eq_one_iff_dvd r).mp
      simpa only [inv_inv, inv_one] using congrArg Inv.inv h
    have hp : ((ξ⁻¹)^r)^m = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, inv_pow, hξ.pow_eq_one, inv_one, one_pow]
    rw [sum_image hi]
    calc
      _ = (a⁻¹)^r * ∑ i ∈ range m, ((ξ⁻¹)^r)^i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold c
        rw [mul_inv, mul_pow, ← inv_pow, ← pow_mul, Nat.mul_comm i, pow_mul]
      _ = 0 := by rw [geom_sum_eq hd, hp, sub_self, zero_div, mul_zero]

end AtomicProfiles
